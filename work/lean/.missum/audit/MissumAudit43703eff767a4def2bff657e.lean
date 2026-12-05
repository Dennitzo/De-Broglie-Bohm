import Lean
import Mathlib


/-
Gewichtete Symmetrie und Normerhaltung der Zeitentwicklung

Diese Datei formalisiert zwei algebraische Tatsachen, auf denen die numerische
Wellenfeldrechnung des reduzierten Modells in `work/phase10_quantisierung.py`
steht.

1. Die Koeffizienten der effektiven eindimensionalen Gleichung,
   mu(n) = e^{3n}/beta und A(n) = hbar^2 beta e^{-3n}/2, erfuellen

       mu(n) * A(n) = hbar^2 / 2,

   also ein von n unabhaengiges Produkt. Genau diese Identitaet macht den
   Differentialoperator selbstadjungiert zum Gewicht mu und das tridiagonale
   Differenzenschema gewichtet symmetrisch.

2. Fuer eine reell symmetrische Matrix H erfuellt der Crank-Nicolson-Schritt
   y - x = (t/2) * i * (H (y + x)) die Relation

       sum_i |y_i|^2 = sum_i |x_i|^2 .

Zusammen liefern beide Saetze die Normerhaltung der verwendeten Zeitintegration.
Die Aussagen sind rein algebraisch; sie behaupten nichts ueber das physikalische
Modell, sondern nur ueber die Diskretisierung.
-/

open Finset

namespace Phase10

/- Abschnitt 0: Das Produkt aus Massendichte und kinetischem Koeffizient -/

theorem produkt_konstant (beta hbar : Real) (n : Real) :
    (Real.exp (3 * n) / beta) * (hbar ^ 2 * beta / 2 * Real.exp (-(3 * n))) = hbar ^ 2 / 2 := by
  have h1 : Real.exp (3 * n) * Real.exp (-(3 * n)) = 1 := by
    rw [Real.exp_add (3 * n) (-(3 * n)), show (3 : Real) * n + -(3 * n) = 0 by ring,
      Real.exp_zero]
  by_cases hb : beta = 0
  · rw [hb, div_zero, zero_mul, mul_zero]
  · field_simp [hb, Real.exp_ne_zero]
    rw [← mul_assoc, h1, mul_one]
    ring

/- Abschnitt 1: Gewichtete Symmetrie des Differenzenschemas -/

variable {N : Nat}

/-- Zwei Gitterpunkte sind benachbart, wenn ihre Indizes sich um eins unterscheiden. -/
def benachbart (i j : Fin N) : Prop :=
  Or (i.val + 1 = j.val) (j.val + 1 = i.val)

theorem benachbart_symm (i j : Fin N) : benachbart i j <-> benachbart j i :=
  And.intro (fun h => Or.intro_right _ h.1) (fun h => Or.intro_right _ h.1)

/-- Die tridiagonale Matrix der Diskretisierung von A(n) d^2 + V(n):
Diagonale -2 A_i/h^2 + V_i, Nachbarzeile A_i/h^2, sonst Null. -/
def H_diskret (A V : Fin N -> Real) (h : Real) : Fin N -> Fin N -> Real := fun i j =>
  if i = j then -2 * A i / h ^ 2 + V i
  else if benachbart i j then A i / h ^ 2 else 0

/-- Ist mu_i = c / A_i, so ist die Matrix gewichtet symmetrisch:
mu_i H_ij = mu_j H_ji fuer alle i, j. -/
theorem symmetrie_gewicht (A V mu : Fin N -> Real) (h c : Real)
    (hA : forall i, A i <> 0) (hmu : forall i, mu i = c / A i) :
    forall i j, mu i * H_diskret A V h i j = mu j * H_diskret A V h j i := by
  intro i j
  rw [hmu i, hmu j]
  by_cases hij : i = j
  · subst hij
    simp [H_diskret]
  · have hjm : j <> i := fun hd => hij hd.symm
    rw [if_neg hij, if_neg hjm]
    by_cases hb : benachbart i j
    · rw [if_pos hb, if_pos (benachbart_symm.mpr hb)]
      field_simp [hA i, hA j]
      ring
    · rw [if_neg hb, if_neg (fun hd => hb (benachbart_symm.mp hd))]
      simp

/-- Die konkreten Koeffizienten des reduzierten Modells erfuellen die
Voraussetzung der gewichteten Symmetrie. -/
theorem symmetrie_reduzierter_Operator (beta hbar : Real) (hbeta : 0 < beta)
    (hbarpos : 0 < hbar) (n : Fin N -> Real) (V : Fin N -> Real) :
    let A := fun i => hbar ^ 2 * beta / 2 * Real.exp (-(3 * n i))
    let mu := fun i => Real.exp (3 * n i) / beta
    forall i j, mu i * H_diskret A V 1 i j = mu j * H_diskret A V 1 j i := by
  intro A mu i j
  refine symmetrie_gewicht A V mu 1 (hbar ^ 2 / 2) ?_ ?_
  · intro i
    positivity
  · intro i
    show Real.exp (3 * n i) / beta = hbar ^ 2 / 2 / (hbar ^ 2 * beta / 2 * Real.exp (-(3 * n i)))
    rw [Real.exp_neg (3 * n i)]
    field_simp [hbeta.ne', pow_ne_zero 2 (Ne.symm (ne_of_lt hbarpos)), Real.exp_ne_zero (3 * n i)]
    ring

/- Abschnitt 2: Normerhaltung des Crank-Nicolson-Schritts -/

/-- Punktweise Identitaet: die Differenz der Betragsquadrate ist der Realteil von
(y - x) * conj (y + x). -/
theorem normSq_diff_re (x y : Complex) :
    normSq (y) - normSq (x) = ((y - x) * star (y + x)).re := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Der Doppelsummand  H_ij u_j conj u_i ist reell, wenn H symmetrisch ist. -/
theorem mischung_reell (H : Fin N -> Fin N -> Real) (hH : forall i j, H i j = H j i)
    (u : Fin N -> Complex) :
    (Finset.sum Finset.univ (fun i => Finset.sum Finset.univ
        (fun j => (H i j : Complex) * u j * star (u i)))).im = 0 := by
  let T : Complex := Finset.sum Finset.univ (fun i => Finset.sum Finset.univ
      (fun j => (H i j : Complex) * u j * star (u i)))
  have hTdef : T = Finset.sum Finset.univ (fun i => Finset.sum Finset.univ
      (fun j => (H i j : Complex) * u j * star (u i))) := rfl
  have hst : star T = Finset.sum Finset.univ (fun i => Finset.sum Finset.univ
      (fun j => (H i j : Complex) * star (u j) * u i)) := by
    rw [hTdef, star_sum, star_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [star_mul, star_star, Complex.conj_ofReal]
    ring
  have hswap : (Finset.sum Finset.univ (fun i => Finset.sum Finset.univ
      (fun j => (H i j : Complex) * star (u j) * u i)))
      = Finset.sum Finset.univ (fun i => Finset.sum Finset.univ
        (fun j => (H i j : Complex) * u j * star (u i))) := by
    rw [sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    show (H j i : Complex) * star (u i) * u j = (H j i : Complex) * u j * star (u i)
    rw [hH j i]
    ring
  have hT : T = star T := by rw [← hst, hswap]
  have h2 : T.im = -T.im := by
    have hz := congrArg Complex.im hT
    rw [Complex.star_def] at hz
    exact hz
  linarith

/-- Hauptsatz: ist die Matrix reell symmetrisch und erfuellen x, y die
Crank-Nicolson-Beziehung y - x = (t/2) * i * H (y + x), so sind die
Betragsquadrate von x und y gleich. -/
theorem cn_norm_erhaltend (H : Fin N -> Fin N -> Real) (hH : forall i j, H i j = H j i)
    (t : Real) (x y : Fin N -> Complex)
    (sys : forall i, y i - x i = ((t / 2 : Complex) * Complex.I) * Finset.sum Finset.univ
        (fun j => (H i j : Complex) * (y j + x j))) :
    Finset.sum Finset.univ (fun i => normSq (y i))
      = Finset.sum Finset.univ (fun i => normSq (x i)) := by
  let u : Fin N -> Complex := fun i => y i + x i
  have hu (i : Fin N) : u i = y i + x i := rfl
  let T : Complex := Finset.sum Finset.univ (fun i => Finset.sum Finset.univ
      (fun j => (H i j : Complex) * u j * star (u i)))
  let S : Complex := Finset.sum Finset.univ (fun i => (y i - x i) * star (u i))
  let a : Complex := (t / 2 : Complex) * Complex.I
  have hTreal : (a * T).re = 0 := by
    have h1 : (a * T).re = -((t / 2 : Real) * T.im) := by
      show (((t / 2 : Complex) * Complex.I) * T).re = -((t / 2 : Real) * T.im)
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h1]
    rw [mischung_reell H hH u]
    ring
  have hS : S = a * T := by
    show Finset.sum Finset.univ (fun i => (y i - x i) * star (u i))
        = (a : Complex) * Finset.sum Finset.univ (fun i => Finset.sum Finset.univ
          (fun j => (H i j : Complex) * u j * star (u i)))
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [sys i, hu i, ← mul_sum]
    ring
  have hre : S.re = Finset.sum Finset.univ (fun i => normSq (y i) - normSq (x i)) := by
    refine (Complex.reAddHom.map_sum _).trans ?_
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hu i, normSq_diff_re]
  have hdiff : Finset.sum Finset.univ (fun i => normSq (y i) - normSq (x i)) = 0 := by
    rw [← hre, hS]
    exact hTreal
  have hfin : Finset.sum Finset.univ (fun i => normSq (y i))
      - Finset.sum Finset.univ (fun i => normSq (x i)) = 0 := by
    rw [← Finset.sum_sub_distrib]
    exact hdiff
  linarith

end Phase10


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
