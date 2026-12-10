/-
Beweis: Einzeit-Uhr: Reparametrisierung der Bohmschen Bahn, Legendre-Transformation der Nullmoden, Dirac-Bedingung im p_nu-Eigenzustand und Flächenzeit
Kapitel: 23
Baut auf: Funktional/Synthese/KonformeOperatorordnung
Aussage: Hat q: R -> R bei t0 die Ableitung v und G: R -> R bei T0 die Ableitung g mit G(T0) = t0, so hat T -> q(G(T)) bei T0 die Ableitung v g, und ist G auf [T1, T2] mit T1 <= T2 stetig und monoton mit G(T1) = t1 und G(T2) = t2, so ist das Bild von [T1, T2] unter T -> q(G(T)) gleich dem Bild von [t1, t2] unter q; die Lagrangefunktion L1 = -vR vnu/(kappa N) - vR^2/(4 kappa N R) + R vP^2/(4 kappa N) + R vF^2/(2 N) der Nullmoden hat nach vnu, vR, vP, vF die Ableitungen -vR/(kappa N), -vnu/(kappa N) - vR/(2 kappa N R), R vP/(2 kappa N) und R vF/N, und sind pnu, pR, pP, pF diese Impulse, so gilt für N, R, kappa ungleich 0 pR vR + pnu vnu + pP vP + pF vF - L1 = N C mit C = -kappa pR pnu + kappa pnu^2/(4 R) + kappa pP^2/R + pF^2/(2 R), und C hat nach pR, pnu, pP, pF die Ableitungen -kappa pnu, -kappa pR + kappa pnu/(2 R), 2 kappa pP/R und pF/R; für reelle hbar, eps, nu0 und komplexes c hat nu -> e^{i eps nu/hbar} c bei nu0 die Ableitung (i eps/hbar) e^{i eps nu0/hbar} c und nu -> (i eps/hbar) e^{i eps nu/hbar} c die Ableitung -(eps^2/hbar^2) e^{i eps nu0/hbar} c; für komplexe Jets u, psi0, psiR, psiPP, psiFF mit u ungleich 0, Psi_Rnu = (i eps/hbar) u psiR, Psi_nunu = -(eps^2/hbar^2) u psi0, Psi_PP = u psiPP, Psi_FF = u psiFF und reelle kappa, hbar, eps, R ungleich 0 ist C Psi = -kappa (-hbar^2 Psi_Rnu) + kappa (-hbar^2 Psi_nunu)/(4 R) + kappa (-hbar^2 Psi_PP)/R + (-hbar^2 Psi_FF)/(2 R) gleich kappa eps u (i hbar psiR - h) mit h = -(kappa eps^2 psi0/4 + kappa (-hbar^2 psiPP) + (-hbar^2 psiFF)/2)/(kappa eps R), und C Psi = 0 gilt genau dann, wenn i hbar psiR = h; für N = 1 und kappa, R ungleich 0 ist -kappa pnu = 1 genau dann, wenn pnu = -1/kappa, und aus C = 0 und pnu = -1/kappa folgt -kappa pR + kappa pnu/(2 R) = -1/(4 R) + kappa^2 pP^2/R + kappa pF^2/(2 R); nicht formalisiert sind die Herkunft der Jets Psi_Rnu, Psi_PP, Psi_FF aus einer Wellenfunktion Psi = e^{i eps nu/hbar} psi (geprüft sind nur die nu-Ableitungen des Phasenfaktors), die Operatorordnung von C, die Lösungstheorie der entstehenden Schrödinger-Gleichung in R und die Integration der Hamiltonschen Gleichungen.
-/

import Mathlib

/-!
Uhrenwahl in der Einzeit-Formulierung (Kapitel 23). Die Lapse-Invarianz der Bohmschen
Bahnen (Satz 6 in Kapitel 22) erscheint hier als Kettenregel: eine neue Zeit T mit
t = G(T) multipliziert die Geschwindigkeit mit dG/dT und lässt das Bild eines
Zeitintervalls unverändert. Die Nullmoden (R, nu, P, Phi) des homogenen Gowdy-Sektors haben
eine in den Geschwindigkeiten quadratische Lagrangefunktion; ihre Legendre-Transformation
ist N mal der Constraint C. Der Operator C wird auf Jets an einem Punkt ausgewertet: die
Jets eines p_nu-Eigenzustands Psi = e^{i eps nu/hbar} psi gehen als Hypothesen ein, nur
die nu-Ableitungen des Phasenfaktors sind als wirkliche Ableitungen geprüft. In der
Flächenzeit-Eichung R' = 1 (N = 1) liefert die Hamiltonsche Gleichung für nu die homogene
Gowdy-Gleichung.
-/

open Complex

noncomputable section

namespace EinzeitUhr

/-- **Reparametrisierung.** Hat q bei t0 die Ableitung v und G bei T0 die Ableitung g mit
G(T0) = t0, so hat T -> q(G(T)) bei T0 die Ableitung v g: die Bohmsche Geschwindigkeit in
der neuen Zeit ist die alte mal dG/dT. -/
theorem reparametrisierung (q G : ℝ → ℝ) (t0 T0 v g : ℝ) (hq : HasDerivAt q v t0)
    (hG : HasDerivAt G g T0) (hT : G T0 = t0) :
    HasDerivAt (q ∘ G) (v * g) T0 := by
  subst hT
  exact hq.comp T0 hG

/-- **Bahn als Menge.** Ist G auf [T1, T2] stetig und monoton mit G(T1) = t1 und
G(T2) = t2, so durchläuft T -> q(G(T)) auf [T1, T2] dieselbe Punktmenge wie q auf
[t1, t2]. -/
theorem bahn_als_menge (q G : ℝ → ℝ) (T1 T2 t1 t2 : ℝ) (hT : T1 ≤ T2)
    (hG : ContinuousOn G (Set.Icc T1 T2)) (hmon : MonotoneOn G (Set.Icc T1 T2))
    (h1 : G T1 = t1) (h2 : G T2 = t2) :
    (q ∘ G) '' Set.Icc T1 T2 = q '' Set.Icc t1 t2 := by
  have hbild : G '' Set.Icc T1 T2 = Set.Icc t1 t2 := by
    subst h1 h2
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hmon (Set.left_mem_Icc.mpr hT) hx hx.1, hmon hx (Set.right_mem_Icc.mpr hT) hx.2⟩
    · exact intermediate_value_Icc hT hG
  rw [Set.image_comp, hbild]

/-- Ableitung einer Parabel: x -> a x^2 + b x + c hat bei x0 die Ableitung 2 a x0 + b. -/
theorem parabel_ableitung (a b c x0 : ℝ) :
    HasDerivAt (fun x => a * x ^ 2 + b * x + c) (2 * a * x0 + b) x0 := by
  convert (((hasDerivAt_pow 2 x0).const_mul a).add ((hasDerivAt_id' x0).const_mul b)).add_const c
    using 1
  ring

/-- Lagrangefunktion erster Ordnung der Nullmoden des homogenen Gowdy-Sektors. -/
def L1 (κ N R vR vnu vP vF : ℝ) : ℝ :=
  -(vR * vnu) / (κ * N) - vR ^ 2 / (4 * κ * N * R) + R * vP ^ 2 / (4 * κ * N)
    + R * vF ^ 2 / (2 * N)

/-- Constraint C = -kappa pR pnu + kappa pnu^2/(4R) + kappa pP^2/R + pF^2/(2R). -/
def Cg (κ R pR pnu pP pF : ℝ) : ℝ :=
  -κ * pR * pnu + κ * pnu ^ 2 / (4 * R) + κ * pP ^ 2 / R + pF ^ 2 / (2 * R)

/-- **Kanonische Impulse.** Die Ableitungen von L1 nach vnu, vR, vP, vF sind
-vR/(kappa N), -vnu/(kappa N) - vR/(2 kappa N R), R vP/(2 kappa N) und R vF/N. -/
theorem impulse_kanonisch (κ N R vR vnu vP vF : ℝ) :
    HasDerivAt (fun x => L1 κ N R vR x vP vF) (-vR / (κ * N)) vnu
      ∧ HasDerivAt (fun x => L1 κ N R x vnu vP vF) (-vnu / (κ * N) - vR / (2 * κ * N * R)) vR
      ∧ HasDerivAt (fun x => L1 κ N R vR vnu x vF) (R * vP / (2 * κ * N)) vP
      ∧ HasDerivAt (fun x => L1 κ N R vR vnu vP x) (R * vF / N) vF := by
  unfold L1
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert parabel_ableitung 0 (-vR / (κ * N))
      (-vR ^ 2 / (4 * κ * N * R) + R * vP ^ 2 / (4 * κ * N) + R * vF ^ 2 / (2 * N)) vnu using 1
    · funext x
      ring
    · ring
  · convert parabel_ableitung (-1 / (4 * κ * N * R)) (-vnu / (κ * N))
      (R * vP ^ 2 / (4 * κ * N) + R * vF ^ 2 / (2 * N)) vR using 1
    · funext x
      ring
    · ring
  · convert parabel_ableitung (R / (4 * κ * N)) 0
      (-(vR * vnu) / (κ * N) - vR ^ 2 / (4 * κ * N * R) + R * vF ^ 2 / (2 * N)) vP using 1
    · funext x
      ring
    · ring
  · convert parabel_ableitung (R / (2 * N)) 0
      (-(vR * vnu) / (κ * N) - vR ^ 2 / (4 * κ * N * R) + R * vP ^ 2 / (4 * κ * N)) vF using 1
    · funext x
      ring
    · ring

/-- **Legendre-Transformation der Nullmoden.** Mit den kanonischen Impulsen ist
pR vR + pnu vnu + pP vP + pF vF - L1 = N C. -/
theorem nullmoden_legendre (κ N R vR vnu vP vF pR pnu pP pF : ℝ) (hκ : κ ≠ 0) (hN : N ≠ 0)
    (hR : R ≠ 0) (hpnu : pnu = -vR / (κ * N))
    (hpR : pR = -vnu / (κ * N) - vR / (2 * κ * N * R)) (hpP : pP = R * vP / (2 * κ * N))
    (hpF : pF = R * vF / N) :
    pR * vR + pnu * vnu + pP * vP + pF * vF - L1 κ N R vR vnu vP vF
      = N * Cg κ R pR pnu pP pF := by
  subst hpnu hpR hpP hpF
  unfold L1 Cg
  field_simp
  ring

/-- **Hamiltonsche Gleichungen für N = 1.** C hat nach pR, pnu, pP, pF die Ableitungen
-kappa pnu (= R'), -kappa pR + kappa pnu/(2R) (= nu'), 2 kappa pP/R (= P') und
pF/R (= Phi'). -/
theorem hamilton_gleichungen (κ R pR pnu pP pF : ℝ) :
    HasDerivAt (fun x => Cg κ R x pnu pP pF) (-κ * pnu) pR
      ∧ HasDerivAt (fun x => Cg κ R pR x pP pF) (-κ * pR + κ * pnu / (2 * R)) pnu
      ∧ HasDerivAt (fun x => Cg κ R pR pnu x pF) (2 * κ * pP / R) pP
      ∧ HasDerivAt (fun x => Cg κ R pR pnu pP x) (pF / R) pF := by
  unfold Cg
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert parabel_ableitung 0 (-κ * pnu)
      (κ * pnu ^ 2 / (4 * R) + κ * pP ^ 2 / R + pF ^ 2 / (2 * R)) pR using 1
    · funext x
      ring
    · ring
  · convert parabel_ableitung (κ / (4 * R)) (-κ * pR)
      (κ * pP ^ 2 / R + pF ^ 2 / (2 * R)) pnu using 1
    · funext x
      ring
    · ring
  · convert parabel_ableitung (κ / R) 0
      (-κ * pR * pnu + κ * pnu ^ 2 / (4 * R) + pF ^ 2 / (2 * R)) pP using 1
    · funext x
      ring
    · ring
  · convert parabel_ableitung (1 / (2 * R)) 0
      (-κ * pR * pnu + κ * pnu ^ 2 / (4 * R) + κ * pP ^ 2 / R) pF using 1
    · funext x
      ring
    · ring

/-- **Phasenfaktor.** nu -> e^{i eps nu/hbar} c hat bei nu0 die Ableitung
(i eps/hbar) e^{i eps nu0/hbar} c, und nu -> (i eps/hbar) e^{i eps nu/hbar} c hat die
Ableitung -(eps^2/hbar^2) e^{i eps nu0/hbar} c. -/
theorem phasen_jets (ħ ε ν0 : ℝ) (c : ℂ) :
    HasDerivAt (fun ν : ℝ => Complex.exp (I * ε * ν / ħ) * c)
        (I * ε / ħ * Complex.exp (I * ε * ν0 / ħ) * c) ν0
      ∧ HasDerivAt (fun ν : ℝ => I * ε / ħ * Complex.exp (I * ε * ν / ħ) * c)
        (-((ε : ℂ) ^ 2 / (ħ : ℂ) ^ 2) * Complex.exp (I * ε * ν0 / ħ) * c) ν0 := by
  have hlin : HasDerivAt (fun ν : ℝ => I * ε * (ν : ℂ) / ħ) (I * ε / ħ) ν0 := by
    convert (((hasDerivAt_id' ν0).ofReal_comp).const_mul (I * (ε : ℂ))).div_const (ħ : ℂ)
      using 1
    simp
  have he := hlin.cexp
  constructor
  · convert he.mul_const c using 1
    ring
  · convert (he.const_mul (I * ε / ħ)).mul_const c using 1
    linear_combination (-((ε : ℂ) ^ 2 / (ħ : ℂ) ^ 2) * Complex.exp (I * ε * ν0 / ħ) * c) * I_mul_I

/-- Constraintoperator C = -kappa p_R p_nu + kappa p_nu^2/(4R) + kappa p_P^2/R + p_Phi^2/(2R)
mit p = -i hbar d, ausgewertet auf den zweiten Jets Psi_Rnu, Psi_nunu, Psi_PP, Psi_FF. -/
def CPsi (κ ħ R : ℝ) (ΨRν Ψνν ΨPP ΨFF : ℂ) : ℂ :=
  -(κ : ℂ) * (-(ħ : ℂ) ^ 2 * ΨRν) + (κ : ℂ) * (-(ħ : ℂ) ^ 2 * Ψνν) / (4 * (R : ℂ))
    + (κ : ℂ) * (-(ħ : ℂ) ^ 2 * ΨPP) / (R : ℂ) + (-(ħ : ℂ) ^ 2 * ΨFF) / (2 * (R : ℂ))

/-- Rechte Seite h der Schrödinger-Gleichung i hbar psi_R = h in der Flächenzeit R. -/
def hS (κ ħ ε R : ℝ) (ψ0 ψPP ψFF : ℂ) : ℂ :=
  -((κ : ℂ) * (ε : ℂ) ^ 2 / 4 * ψ0 + (κ : ℂ) * (-(ħ : ℂ) ^ 2 * ψPP) + (-(ħ : ℂ) ^ 2 * ψFF) / 2)
    / ((κ : ℂ) * (ε : ℂ) * (R : ℂ))

/-- **Dirac-Bedingung im p_nu-Eigenzustand.** Für die Jets von Psi = u psi mit
u = e^{i eps nu/hbar} ist C Psi = kappa eps u (i hbar psi_R - h); für kappa eps u
ungleich 0 gilt C Psi = 0 genau dann, wenn i hbar psi_R = h (Schrödinger-Gleichung in
der Flächenzeit R). -/
theorem dirac_sektor (κ ħ ε R : ℝ) (u ψ0 ψR ψPP ψFF ΨRν Ψνν ΨPP ΨFF : ℂ)
    (hκ : κ ≠ 0) (hħ : ħ ≠ 0) (hε : ε ≠ 0) (hR : R ≠ 0) (hu : u ≠ 0)
    (h1 : ΨRν = I * ε / ħ * u * ψR) (h2 : Ψνν = -((ε : ℂ) ^ 2 / (ħ : ℂ) ^ 2) * u * ψ0)
    (h3 : ΨPP = u * ψPP) (h4 : ΨFF = u * ψFF) :
    CPsi κ ħ R ΨRν Ψνν ΨPP ΨFF = κ * ε * u * (I * ħ * ψR - hS κ ħ ε R ψ0 ψPP ψFF)
      ∧ (CPsi κ ħ R ΨRν Ψνν ΨPP ΨFF = 0 ↔ I * ħ * ψR = hS κ ħ ε R ψ0 ψPP ψFF) := by
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ
  have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hħ
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR
  have key : CPsi κ ħ R ΨRν Ψνν ΨPP ΨFF
      = κ * ε * u * (I * ħ * ψR - hS κ ħ ε R ψ0 ψPP ψFF) := by
    subst h1 h2 h3 h4
    unfold CPsi hS
    field_simp
    ring
  refine ⟨key, ?_⟩
  have hne : (κ : ℂ) * ε * u ≠ 0 := mul_ne_zero (mul_ne_zero hκ' hε') hu
  rw [key, mul_eq_zero, sub_eq_zero]
  exact ⟨fun h => h.resolve_left hne, fun h => Or.inr h⟩

/-- **Flächenzeit-Eigenwert.** Für N = 1 ist R' = -kappa pnu; R' = 1 gilt genau dann,
wenn pnu = -1/kappa, und auf der Constraintfläche C = 0 ist dann
nu' = -kappa pR + kappa pnu/(2R) = -1/(4R) + kappa^2 pP^2/R + kappa pF^2/(2R), die
homogene Gowdy-Gleichung mit P' = 2 kappa pP/R und Phi' = pF/R. -/
theorem flaechenzeit_eigenwert (κ R pR pnu pP pF : ℝ) (hκ : κ ≠ 0) (hR : R ≠ 0) :
    (-κ * pnu = 1 ↔ pnu = -1 / κ)
      ∧ (Cg κ R pR pnu pP pF = 0 → pnu = -1 / κ →
        -κ * pR + κ * pnu / (2 * R)
          = -1 / (4 * R) + κ ^ 2 * pP ^ 2 / R + κ * pF ^ 2 / (2 * R)) := by
  constructor
  · rw [eq_div_iff hκ]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  · intro hC hp
    subst hp
    have key : -κ * pR + κ * (-1 / κ) / (2 * R)
        - (-1 / (4 * R) + κ ^ 2 * pP ^ 2 / R + κ * pF ^ 2 / (2 * R))
        = -κ * Cg κ R pR (-1 / κ) pP pF := by
      unfold Cg
      field_simp
      ring
    rw [hC, mul_zero, sub_eq_zero] at key
    exact key

end EinzeitUhr

end
