import Lean
import Mathlib
/-
Beweis: Exakter diskreter Bindungsstrom des Crank-Nicolson-Schritts und Schwerpunktsbilanz
Kapitel: 19
Baut auf: Funktional/Modenturm/Quantisierung
Aussage: Erfüllt ein innerer Gitterpunkt i den Crank-Nicolson-Schritt psi+_i - psi-_i = -i tau ((-2A_i/h^2 + V_i) u_i + (A_i/h^2)(u_(i+1) + u_(i-1))) mit u = psi+ + psi-, reellen A_i, V_i, h, tau und gilt mu_i A_i = c, so ist mu_i(|psi+_i|^2 - |psi-_i|^2) = P_(i,i+1) - P_(i-1,i) mit dem Bindungsstrom P_(j,j+1) = tau (c/h^2) Im(u_(j+1) conj u_j) (tau = Delta t/(2 hbar)); für jede Folge F und Gitterorte x_i = x_0 + i h gilt die Abel-Summation sum_(i<=N) x_i (F_i - F_(i-1)) = x_N F_N - h sum_(i<N) F_i (F_(-1) = 0), bei verschwindendem Randstrom F_N = 0 also die Schwerpunktsbilanz Delta(M <n>) = -h sum P_(i,i+1), und die Gesamtmasse ändert sich um F_N.
-/



/-!
Abschnitt 19.13, Rekonstruktion der Konfiguration. Die Normerhaltung und die gewichtete
Symmetrie des Schemas stehen in `Quantisierung`; hier folgt die lokale Kontinuitaet des
Schritts mit exaktem Bindungsstrom und die teleskopierende Schwerpunktsbilanz.
-/

noncomputable section

open Complex Finset

namespace Bindungsstrom

/-- |a|^2 - |b|^2 = Re((a - b) conj(a + b)). -/
theorem normSq_differenz (a b : ℂ) :
    Complex.normSq a - Complex.normSq b = ((a - b) * (starRingEnd ℂ) (a + b)).re := by
  simp [Complex.normSq_apply, Complex.mul_re]
  ring

/-- Lokale diskrete Kontinuitaet am inneren Gitterpunkt i, mit a = A_i/h^2 und
kappa = c/h^2 = mu_i A_i/h^2. -/
theorem lokale_kontinuitaet (ψp ψm um uq : ℂ) (τ a V μ κ : ℝ)
    (hcn : ψp - ψm = -I * τ * ((-2 * a + V) * (ψp + ψm) + a * (uq + um)))
    (hc : μ * a = κ) :
    μ * (Complex.normSq ψp - Complex.normSq ψm)
      = τ * κ * (uq * (starRingEnd ℂ) (ψp + ψm)).im
        - τ * κ * ((ψp + ψm) * (starRingEnd ℂ) um).im := by
  rw [normSq_differenz, hcn, ← hc]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  simp
  ring

/-- Spezialisierung auf a = A/h^2 und kappa = c/h^2 mit mu A = c. -/
theorem bindungsstrom (ψp ψm um uq : ℂ) (τ A V h μ c : ℝ)
    (hcn : ψp - ψm = -I * τ * ((-2 * ((A / h ^ 2 : ℝ) : ℂ) + V) * (ψp + ψm)
      + ((A / h ^ 2 : ℝ) : ℂ) * (uq + um)))
    (hc : μ * A = c) :
    μ * (Complex.normSq ψp - Complex.normSq ψm)
      = τ * (c / h ^ 2) * (uq * (starRingEnd ℂ) (ψp + ψm)).im
        - τ * (c / h ^ 2) * ((ψp + ψm) * (starRingEnd ℂ) um).im :=
  lokale_kontinuitaet ψp ψm um uq τ (A / h ^ 2) V μ (c / h ^ 2) hcn (by rw [← hc]; ring)

/-- Abel-Summation fuer Gitterorte x_i = x_0 + i h. -/
theorem abel_summation (F : ℕ → ℝ) (x0 h : ℝ) (N : ℕ) :
    ∑ i ∈ range (N + 1), (x0 + i * h) * (F i - (if i = 0 then 0 else F (i - 1)))
      = (x0 + N * h) * F N - h * ∑ i ∈ range N, F i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ, if_neg (Nat.succ_ne_zero N)]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

/-- Massenbilanz: die Summe der Quellen ist der Randstrom F_N. -/
theorem massenbilanz (F : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (N + 1), (F i - (if i = 0 then 0 else F (i - 1))) = F N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, if_neg (Nat.succ_ne_zero N)]
    simp

/-- Schwerpunktsbilanz bei verschwindendem Randstrom. -/
theorem schwerpunkt (F : ℕ → ℝ) (x0 h : ℝ) (N : ℕ) (hF : F N = 0) :
    ∑ i ∈ range (N + 1), (x0 + i * h) * (F i - (if i = 0 then 0 else F (i - 1)))
      = -(h * ∑ i ∈ range N, F i) := by
  rw [abel_summation, hF]
  ring

end Bindungsstrom


run_cmd do
  let env ← Lean.getEnv
  let names := env.constants.foldStage2 (fun names name ci =>
    match ci with
    | .thmInfo _ => names.push name
    | _ => names) (#[] : Array Lean.Name)
  let mut proofs : Array Lean.Json := #[]
  for name in names do
    let axioms ← Lean.collectAxioms name
    let some info := env.find? name | continue
    let statement ← Lean.Elab.Command.liftTermElabM do
      return (← Lean.Meta.ppExpr info.type).pretty
    proofs := proofs.push (Lean.Json.mkObj [("declaration", Lean.toJson name.toString), ("statement", Lean.toJson statement), ("axioms", Lean.toJson (axioms.map Lean.Name.toString))])
  Lean.logInfo ("MISSUM_AXIOM_AUDIT:" ++ (Lean.Json.mkObj [("proofs", Lean.toJson proofs)]).compress)
