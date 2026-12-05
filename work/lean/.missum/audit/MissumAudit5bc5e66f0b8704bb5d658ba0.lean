import Lean
import Mathlib
/-
Beweis: Der singuläre chirale Einzelzweig
Kapitel: 11
Baut auf: Bounce/Interferenz/InterferenzZustand; Bounce/Minisuperspace/ReduktionLegendre
Aussage: Hängt die Amplitude nur von phi + alpha ab, so verschwindet R_alpha_alpha - R_phi_phi und damit Q; der chirale Zustand f(phi+alpha) hat beide Phasengradienten gleich k_eff = sigma/(sigma^2+s_0^2) > 0, die Führung erhält s_0 = phi + alpha, und alpha(t) = log(a(0)^3 - 3 beta k_eff t)/3 löst die Führung mit a^3 = a(0)^3 - 3 beta k_eff t, erreicht a = 0 bei t_s = a(0)^3/(3 beta k_eff) und hat mit Delta = t_s - t die Invarianten H = -1/(3 Delta), Hdot = -1/(3 Delta^2), R = -2/(3 Delta^2) und K = 20/(27 Delta^4).
-/



namespace ChiralerZweig
noncomputable section

/-- Eine Amplitude r(phi + alpha) erfüllt r_alpha_alpha = r_phi_phi, also Q = 0. -/
theorem chiral_amplitude_wave (r : ℝ → ℝ) (a p : ℝ) :
    deriv (fun x => deriv (fun y => r (p+y)) x) a-
      deriv (fun y => deriv (fun z => r (z+a)) y) p=0 := by
  have e1 : (fun x => deriv (fun y => r (p+y)) x)=fun x => deriv r (p+x) := by
    funext x; exact deriv_comp_const_add r p x
  have e2 : (fun y => deriv (fun z => r (z+a)) y)=fun y => deriv r (y+a) := by
    funext y; exact deriv_comp_add_const r a y
  rw [e1, e2, deriv_comp_const_add, deriv_comp_add_const, add_comm, sub_self]

theorem chiral_quantum_potential_zero (r raa rpp : ℝ) (hr : r ≠ 0) (h : raa-rpp=0) :
    (raa-rpp)/(2*r)=0 := by
  rw [h, zero_div]

/-- Phasengradient von f(s) = 1/(sigma - i s) = g + i B: (g B' - B g')/(g^2 + B^2) = sigma/(sigma^2+s^2). -/
theorem chiral_phase_gradient (s x : ℝ) (hs : 0 < s) :
    (s/(s^2+x^2)*((s^2-x^2)/(s^2+x^2)^2)-x/(s^2+x^2)*(-2*s*x/(s^2+x^2)^2))/
      ((s/(s^2+x^2))^2+(x/(s^2+x^2))^2)=s/(s^2+x^2) := by
  have hq : s^2+x^2 ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

theorem keff_pos (s x : ℝ) (hs : 0 < s) : 0 < s/(s^2+x^2) := by positivity

/-- Die Führung erhält s_0 = phi + alpha, da P_alpha = P_phi. -/
theorem chiral_invariant (al ph : ℝ → ℝ) (t b u k : ℝ)
    (hal : HasDerivAt al (-b*u*k) t) (hph : HasDerivAt ph (b*u*k) t) :
    HasDerivAt (fun x => ph x+al x) 0 t := by
  convert hph.add hal using 1
  ring

/-- Explizite Lösung alpha(t) = log(A(t))/3 mit A(t) = a(0)^3 - 3 beta k t. -/
def A (a0 b k t : ℝ) := a0^3-3*b*k*t
def alpha (a0 b k t : ℝ) := Real.log (A a0 b k t)/3

theorem alpha_derivative (a0 b k t : ℝ) (hA : 0 < A a0 b k t) :
    HasDerivAt (alpha a0 b k) (-(b*k)/A a0 b k t) t := by
  have hd : HasDerivAt (A a0 b k) (-3*b*k) t := by
    have h := ((hasDerivAt_id t).const_mul (3*b*k)).const_sub (a0^3)
    convert h using 1
    ring
  have h := (hd.log hA.ne').div_const 3
  convert h using 1
  field_simp
  ring

/-- Die Lösung erfüllt die Führung alphadot = -beta e^(-3 alpha) k_eff, und a^3 = e^(3 alpha) = A. -/
theorem alpha_guidance (a0 b k t : ℝ) (hA : 0 < A a0 b k t) :
    Real.exp (3*alpha a0 b k t)=A a0 b k t ∧
      -(b*k)/A a0 b k t= -b*Real.exp (-3*alpha a0 b k t)*k := by
  have he : Real.exp (3*alpha a0 b k t)=A a0 b k t := by
    unfold alpha
    rw [show 3*(Real.log (A a0 b k t)/3)=Real.log (A a0 b k t) by ring, Real.exp_log hA]
  refine ⟨he, ?_⟩
  rw [show -3*alpha a0 b k t= -(3*alpha a0 b k t) by ring, Real.exp_neg, he]
  field_simp

/-- Endliche Eigenzeit: A(t_s) = 0 mit t_s = a(0)^3/(3 beta k), und A = 3 beta k Delta. -/
theorem singular_time (a0 b k t : ℝ) (hb : 0 < b) (hk : 0 < k) :
    A a0 b k (a0^3/(3*b*k))=0 ∧ A a0 b k t=3*b*k*(a0^3/(3*b*k)-t) := by
  have h : 3*b*k ≠ 0 := by positivity
  unfold A
  constructor
  · field_simp; ring
  · field_simp; ring

/-- Hubble-Rate H = -1/(3 Delta). -/
theorem hubble_chiral (a0 b k t : ℝ) (hb : 0 < b) (hk : 0 < k) (ht : t < a0^3/(3*b*k)) :
    -(b*k)/A a0 b k t= -1/(3*(a0^3/(3*b*k)-t)) := by
  rw [(singular_time a0 b k t hb hk).2]
  have hD : a0^3/(3*b*k)-t ≠ 0 := by linarith
  have hb0 : b ≠ 0 := hb.ne'
  have hk0 : k ≠ 0 := hk.ne'
  field_simp

/-- Hdot = -1/(3 Delta^2) als echte Ableitung von H(t) = -1/(3(t_s - t)). -/
theorem hubble_chiral_derivative (ts t : ℝ) (ht : t < ts) :
    HasDerivAt (fun x => -1/(3*(ts-x))) (-1/(3*(ts-t)^2)) t := by
  have hD : 3*(ts-t) ≠ 0 := by
    have : 0 < ts-t := by linarith
    positivity
  have hden : HasDerivAt (fun x => 3*(ts-x)) (-3) t := by
    have h := ((hasDerivAt_id t).const_sub ts).const_mul 3
    convert h using 1
  have h := (hasDerivAt_const t (-1:ℝ)).div hden hD
  convert h using 1
  have hD' : ts-t ≠ 0 := by linarith
  field_simp
  ring

/-- Krümmungsinvarianten R = -2/(3 Delta^2), K = 20/(27 Delta^4). -/
theorem chiral_curvature (d : ℝ) (hd : d ≠ 0) :
    6*(-1/(3*d^2)+2*(-1/(3*d))^2)= -2/(3*d^2) ∧
      12*((-1/(3*d^2)+(-1/(3*d))^2)^2+(-1/(3*d))^4)=20/(27*d^4) := by
  constructor
  · field_simp; ring
  · field_simp; ring

end
end ChiralerZweig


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
