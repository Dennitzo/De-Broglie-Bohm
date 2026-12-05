import Lean
import Mathlib
/-
Beweis: Exakte diskrete Kontinuität des Crank-Nicolson-Dirac-Schritts
Kapitel: 23
Baut auf: Relativistisch/Dirac/DiracStromErhaltung
Aussage: Auf einem periodischen Gitter ZMod n (n > 0) mit Gitterabstand h ungleich 0, Zeitschritt dt und Masse m erfülle der Zweikomponentenspinor (u, v) den Crank-Nicolson-Schritt psi' - psi = -i dt H psi_mid mit psi_mid = (psi + psi')/2 und H = -i sigma_x D + m sigma_z, D die zentrale Differenz (psi_{i+1} - psi_{i-1})/(2h); dann gilt an jedem Gitterpunkt die exakte Bilanz rho'_i - rho_i = -(dt/h)(J_{i+1/2} - J_{i-1/2}) mit rho = |u|^2 + |v|^2 und dem Link-Strom J_{i+1/2} = Re(conj(u_mid,i) v_mid,i+1 + conj(v_mid,i) u_mid,i+1), der Massenterm trägt nicht bei, und die Gesamtnorm ist exakt erhalten.
-/



namespace DiskreteDiracBilanz

open Complex ComplexConjugate

noncomputable section

variable {n : ℕ}

/-- Mittelwert psi_mid = (psi + psi')/2 einer Komponente. -/
def mid (a a' : ZMod n → ℂ) (i : ZMod n) : ℂ := (a i + a' i) / 2

/-- Link-Strom J_{i+1/2} = Re(psi_mid,i^dagger sigma_x psi_mid,i+1). -/
def link (u u' v v' : ZMod n → ℂ) (i : ZMod n) : ℝ :=
  (conj (mid u u' i) * mid v v' (i + 1) + conj (mid v v' i) * mid u u' (i + 1)).re

def dens (u v : ZMod n → ℂ) (i : ZMod n) : ℝ := normSq (u i) + normSq (v i)

/-- Kernidentität für einen Gitterpunkt in Mittelwertvariablen. -/
theorem local_core (a b ap am bp bm du dv : ℂ) (h dt m : ℝ) (hh : h ≠ 0)
    (hu : du = -I * dt * (-I * (bp - bm) / (2 * h) + m * a))
    (hv : dv = -I * dt * (-I * (ap - am) / (2 * h) - m * b)) :
    normSq (a + du / 2) + normSq (b + dv / 2) - (normSq (a - du / 2) + normSq (b - dv / 2))
      = -(dt / h) * ((conj a * bp + conj b * ap).re - (conj am * b + conj bm * a).re) := by
  subst hu hv
  simp only [normSq_apply, add_re, sub_re, mul_re, mul_im, add_im, sub_im, div_re, div_im,
    neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im, conj_re, conj_im]
  norm_num
  field_simp
  ring

/-- Lokale Bilanz des Crank-Nicolson-Schritts. -/
theorem local_balance (u u' v v' : ZMod n → ℂ) (h dt m : ℝ) (hh : h ≠ 0) (i : ZMod n)
    (hu : u' i - u i = -I * dt * (-I * (mid v v' (i + 1) - mid v v' (i - 1)) / (2 * h)
      + m * mid u u' i))
    (hv : v' i - v i = -I * dt * (-I * (mid u u' (i + 1) - mid u u' (i - 1)) / (2 * h)
      - m * mid v v' i)) :
    dens u' v' i - dens u v i = -(dt / h) * (link u u' v v' i - link u u' v v' (i - 1)) := by
  have hc := local_core (mid u u' i) (mid v v' i) (mid u u' (i + 1)) (mid u u' (i - 1))
    (mid v v' (i + 1)) (mid v v' (i - 1)) (u' i - u i) (v' i - v i) h dt m hh hu hv
  have e1 : mid u u' i + (u' i - u i) / 2 = u' i := by unfold mid; ring
  have e2 : mid v v' i + (v' i - v i) / 2 = v' i := by unfold mid; ring
  have e3 : mid u u' i - (u' i - u i) / 2 = u i := by unfold mid; ring
  have e4 : mid v v' i - (v' i - v i) / 2 = v i := by unfold mid; ring
  rw [e1, e2, e3, e4] at hc
  unfold dens
  rw [hc]
  unfold link
  rw [sub_add_cancel]
  congr 2

/-- Der Massenterm trägt zur Bilanz nicht bei: Im(m (|a|^2 - |b|^2)) = 0. -/
theorem mass_no_flux (a b : ℂ) (m : ℝ) :
    (conj a * (m * a) + conj b * (-(m * b))).im = 0 := by
  simp only [add_im, mul_im, neg_im, conj_re, conj_im, ofReal_re, ofReal_im, mul_re, neg_re]
  ring

/-- Erhaltung der Gesamtnorm auf dem periodischen Gitter. -/
theorem norm_conserved [NeZero n] (u u' v v' : ZMod n → ℂ) (h dt m : ℝ) (hh : h ≠ 0)
    (hu : ∀ i, u' i - u i = -I * dt * (-I * (mid v v' (i + 1) - mid v v' (i - 1)) / (2 * h)
      + m * mid u u' i))
    (hv : ∀ i, v' i - v i = -I * dt * (-I * (mid u u' (i + 1) - mid u u' (i - 1)) / (2 * h)
      - m * mid v v' i)) :
    ∑ i, dens u' v' i = ∑ i, dens u v i := by
  have hloc : ∀ i, dens u' v' i - dens u v i
      = -(dt / h) * (link u u' v v' i - link u u' v v' (i - 1)) :=
    fun i => local_balance u u' v v' h dt m hh i (hu i) (hv i)
  have hshift : ∑ i : ZMod n, link u u' v v' (i - 1) = ∑ i : ZMod n, link u u' v v' i :=
    Fintype.sum_equiv (Equiv.subRight 1) _ _ (fun _ => rfl)
  have htot : ∑ i, (dens u' v' i - dens u v i) = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => hloc i), ← Finset.mul_sum, Finset.sum_sub_distrib,
      hshift, sub_self, mul_zero]
  rw [Finset.sum_sub_distrib] at htot
  linarith

end

end DiskreteDiracBilanz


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
