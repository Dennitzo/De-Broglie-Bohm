import Lean
import Mathlib
/-
Beweis: Gewichtete Symmetrie und Crank-Nicolson-Normerhaltung
Kapitel: 19
Baut auf: Funktional/Modenturm/Kette/KorrigierteKette; Basis/SchroedingerKontinuitaet
Aussage: Das Differenzenschema mit A(n) = hbar^2 beta e^(-3n)/2 und mu(n) = e^(3n) ist gewichtet symmetrisch, und Crank-Nicolson erhält die Norm.
-/



/-
Gewichtete Symmetrie des Differenzenschemas und Normerhaltung der
Crank-Nicolson-Zeitentwicklung

Diese Datei formalisiert zwei algebraische Tatsachen, auf denen die numerische
Wellenfeldrechnung des reduzierten Modells in work/phase10_quantisierung.py
beruht.

Erstens: Die Koeffizienten der effektiven eindimensionalen Gleichung haben die
Form A(n) = hbar^2 beta / 2 * exp(-3n) als kinetischer Vorfaktor und
mu(n) = exp(3n) als Gewichtsdichte. Fuer sie gilt die Produktidentitaet

    mu(n) * A(n) = hbar^2 beta / 2,

die nicht von n abhaengt. Da das Produkt konstant ist, ist die zugehoerige
Dreidiagonalmatrix selbstadjungiert zum Gewicht mu, und zwar unabhaengig von
der konkreten Form des Potentials V.

Zweitens: Fuer eine reell symmetrische Matrix H erfuellt der implizite
Crank-Nicolson-Schritt y - x = (t/2) * i * H (y + x) die Relation

    sum_i normSq (y i) = sum_i normSq (x i).

Zusammen liefern beide Saetze die Normerhaltung der verwendeten Zeitintegration
auf dem reduzierten Konfigurationsraum. Die Aussagen sind rein algebraisch; sie
behaupten nichts ueber das physikalische Modell, sondern nur ueber die
Diskretisierung seines Operators.
-/

namespace Phase10

/- Abschnitt 0: Produkt aus Massendichte und kinetischem Koeffizient -/

/-- Produkt der Exponentialfaktoren. -/
theorem exp_kehrwert (n : Real) : Real.exp (-(3 * n)) * Real.exp (3 * n) = 1 := by
  rw [Real.exp_neg (3 * n)]
  field_simp [Real.exp_ne_zero (3 * n)]

/-- Die divisionsfreie Produktidentitaet des reduzierten Modells: fuer alle
reellen beta, hbar und n gilt exp(3n) * (hbar^2 beta / 2 * exp(-3n))
= hbar^2 beta / 2. -/
theorem produkt_konstant (beta hbar : Real) (n : Real) :
    Real.exp (3 * n) * (hbar ^ 2 * beta / 2 * Real.exp (-(3 * n))) = hbar ^ 2 * beta / 2 := by
  rw [mul_comm (Real.exp (3 * n)) _, mul_assoc, exp_kehrwert n, mul_one]

/- Abschnitt 1: Entscheidbare Nachbarschaft und Dreidiagonalmatrix -/

variable {N : Nat}

/-- Gitterabstand der Indizes als natuerliche Zahl. -/
def abstand (i j : Fin N) : Nat :=
  if i.val ≤ j.val then j.val - i.val else i.val - j.val

theorem abstand_symm (i j : Fin N) : abstand i j = abstand j i := by
  unfold abstand
  by_cases h : i.val ≤ j.val
  · by_cases h' : j.val ≤ i.val
    · rw [if_pos h, if_pos h']
      omega
    · rw [if_pos h, if_neg h']
  · rw [if_neg h, if_pos (Nat.le_of_not_le h)]

/-- Zwei Gitterpunkte sind benachbart, wenn ihre Indizes sich um eins
unterscheiden. -/
def benachbart (i j : Fin N) : Prop := abstand i j = 1

instance (i j : Fin N) : Decidable (benachbart i j) := Nat.decEq (abstand i j) 1

/-- Nachbarschaft ist symmetrisch. -/
theorem benachbart_swap (i j : Fin N) (h : benachbart i j) : benachbart j i := by
  unfold benachbart at h ⊢
  rw [abstand_symm j i]
  exact h

/-- Die Dreidiagonalmatrix der Diskretisierung von A(n) d^2 + V(n) auf dem
Gitter mit Weite h: Diagonale -2 A_i / h^2 + V_i, Nachbarzeile A_i / h^2,
sonst Null. -/
noncomputable def H_diskret (A V : Fin N -> Real) (h : Real) :
    Fin N -> Fin N -> Real := fun i j =>
  if i = j then -2 * A i / h ^ 2 + V i
  else if benachbart i j then A i / h ^ 2
  else 0

theorem H_diag (A V : Fin N -> Real) (h : Real) (i : Fin N) :
    H_diskret A V h i i = -2 * A i / h ^ 2 + V i := by
  simp [H_diskret]

theorem H_off_yes (A V : Fin N -> Real) (h : Real) (i j : Fin N)
    (hij : i ≠ j) (hb : benachbart i j) : H_diskret A V h i j = A i / h ^ 2 := by
  simp [H_diskret, hij, hb]

theorem H_off_not (A V : Fin N -> Real) (h : Real) (i j : Fin N)
    (hij : i ≠ j) (hb : ¬ benachbart i j) : H_diskret A V h i j = 0 := by
  simp [H_diskret, hij, hb]

/-- Multiplikative Balance: A_j H_ij = A_i H_ji fuer alle Indizes. Diese
Eigenschaft haengt nur an der Bauart der Matrix, nicht an den Koeffizienten. -/
theorem H_balance (A V : Fin N -> Real) (h : Real) :
    ∀ i j, A j * H_diskret A V h i j = A i * H_diskret A V h j i := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [H_diag]
  · by_cases hb : benachbart i j
    · rw [H_off_yes A V h i j hij hb,
        H_off_yes A V h j i (Ne.symm hij) (benachbart_swap i j hb)]
      ring
    · rw [H_off_not A V h i j hij hb, H_off_not A V h j i (Ne.symm hij)
        (fun hh => hb (benachbart_swap j i hh))]
      simp

/-- Gewichtete Symmetrie: ist mu_i * A_i = c unabhaengig von i und ist jedes
A_i von Null verschieden, so gilt mu_i H_ij = mu_j H_ji. Genau das ist die
algebraische Form der Selbstadjungiertheit des Differenzoperators zum Gewicht
mu, hier ohne Verteilungen und ohne Randterme. -/
theorem gewichtete_symmetrie (A V mu : Fin N -> Real) (h c : Real)
    (hA : ∀ i, A i ≠ 0) (hmu : ∀ i, mu i * A i = c) :
    ∀ i j, mu i * H_diskret A V h i j = mu j * H_diskret A V h j i := by
  have hbal := H_balance (A := A) (V := V) h
  intro i j
  have hi : mu i = c / A i := (eq_div_iff (hA i)).mpr (hmu i)
  have hj : mu j = c / A j := (eq_div_iff (hA j)).mpr (hmu j)
  rw [hi, hj]
  have hbalij := hbal i j
  field_simp [hA i, hA j]
  linear_combination (norm := ring) c * hbalij

/-- Instanziierung auf das reduzierte Modell: mit A_i = hbar^2 beta / 2 *
exp(-3 n_i) und mu_i = exp(3 n_i) erfuellt das Gewicht die Voraussetzung der
gewichteten Symmetrie, sofern beta und hbar positiv sind. -/
theorem symmetrie_reduzierter_Operator (beta hbar : Real) (hbeta : 0 < beta)
    (hbarpos : 0 < hbar) (n : Fin N -> Real) (V : Fin N -> Real) :
    let A := fun i => hbar ^ 2 * beta / 2 * Real.exp (-(3 * n i))
    let mu := fun i => Real.exp (3 * n i)
    ∀ i j, mu i * H_diskret A V 1 i j = mu j * H_diskret A V 1 j i := by
  intro A mu
  refine gewichtete_symmetrie A V mu 1 (hbar ^ 2 * beta / 2) ?_ ?_
  · intro i
    positivity
  · intro i
    exact produkt_konstant beta hbar (n i)

/- Abschnitt 2: Normerhaltung des Crank-Nicolson-Schritts -/

/-- Punktuell: die Differenz der Betragsquadrate ist der Realteil von
(y - x) * conj (y + x). -/
theorem normSq_diff_re (x y : Complex) :
    Complex.normSq y - Complex.normSq x = ((y - x) * star (y + x)).re := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp
  ring

/-- Der Realteil vertauscht mit endlichen Summen. -/
theorem re_map_sum {a : Type} [DecidableEq a] (f : a -> Complex) (s : Finset a) :
    (Finset.sum s f).re = Finset.sum s (fun i => (f i).re) := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro i t hit ih
    rw [Finset.sum_insert hit, Finset.sum_insert hit, Complex.add_re, ih]

/-- Die komplexe Konjugation vertauscht mit endlichen Summen. -/
theorem star_map_sum {a : Type} [DecidableEq a] (f : a -> Complex) (s : Finset a) :
    star (Finset.sum s f) = Finset.sum s (fun i => star (f i)) := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro i t hit ih
    rw [Finset.sum_insert hit, Finset.sum_insert hit, star_add, ih]

/-- Der Doppelsummand H_ij u_j conj(u_i) ist reell, wenn H symmetrisch ist. -/
theorem mischung_reell (H : Fin N -> Fin N -> Real) (hH : ∀ i j, H i j = H j i)
    (u : Fin N -> Complex) :
    (Finset.sum Finset.univ (fun i => Finset.sum Finset.univ
        (fun j => (H i j : Complex) * u j * star (u i)))).im = 0 := by
  set T : Complex := Finset.sum Finset.univ (fun i => Finset.sum Finset.univ
      (fun j => (H i j : Complex) * u j * star (u i))) with hTdef
  have hst : star T = Finset.sum Finset.univ (fun i => Finset.sum Finset.univ
      (fun j => (H i j : Complex) * star (u j) * u i)) := by
    rw [hTdef, star_map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [star_map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp
  have hswap : (Finset.sum Finset.univ (fun i => Finset.sum Finset.univ
      (fun j => (H i j : Complex) * star (u j) * u i))) = T := by
    rw [hTdef, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [hH b a]
    ring
  have hT : T = star T := by rw [hst, hswap]
  have hz := congrArg Complex.im hT
  rw [Complex.star_def, Complex.conj_im] at hz
  linarith

/-- Der Realteil des Produkts einer reellen Zahl mit i und einer reellen
komplexen Zahl ist Null. -/
theorem re_imaginaer_null (c e : Complex) (hc : c.im = 0) (he : e.im = 0) :
    (c * Complex.I * e).re = 0 := by
  have h1 : (c * Complex.I).re = -c.im := by
    show (c * Complex.I).re = -c.im
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  have h2 : (c * Complex.I).im = c.re := by
    show (c * Complex.I).im = c.re
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [Complex.mul_re, h1, h2, hc, he]
  ring

/-- Hauptsatz: ist H reell symmetrisch und erfuellen x und y die
Crank-Nicolson-Beziehung y - x = (t/2) * i * H (y + x), so sind die Summen der
Betragsquadrate von x und y gleich. -/
theorem cn_norm_erhaltend (H : Fin N -> Fin N -> Real) (hH : ∀ i j, H i j = H j i)
    (t : Real) (x y : Fin N -> Complex)
    (sys : ∀ i, y i - x i = ((t / 2 : Complex) * Complex.I) * Finset.sum Finset.univ
        (fun j => (H i j : Complex) * (y j + x j))) :
    Finset.sum Finset.univ (fun i => Complex.normSq (y i))
      = Finset.sum Finset.univ (fun i => Complex.normSq (x i)) := by
  let u : Fin N -> Complex := fun i => y i + x i
  have hu (i : Fin N) : u i = y i + x i := rfl
  set T2 : Complex := Finset.sum Finset.univ (fun i => Finset.sum Finset.univ
      (fun j => (H i j : Complex) * u j * star (u i))) with hT2def
  have hre : (Finset.sum Finset.univ (fun i => (y i - x i) * star (u i))).re
      = Finset.sum Finset.univ (fun i => Complex.normSq (y i) - Complex.normSq (x i)) := by
    rw [re_map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hu i]
    exact (normSq_diff_re (x i) (y i)).symm
  have hsum : Finset.sum Finset.univ (fun i => (y i - x i) * star (u i))
      = ((t / 2 : Complex) * Complex.I) * T2 := by
    rw [hT2def, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hfu : (fun j => (H i j : Complex) * (y j + x j))
        = (fun j => (H i j : Complex) * u j) := by
      funext j
      rw [← hu j]
    rw [sys i, hfu, mul_assoc, Finset.sum_mul]
  have hzero : (((t / 2 : Complex) * Complex.I) * T2).re = 0 :=
    re_imaginaer_null (t / 2 : Complex) T2 (by simp) (mischung_reell H hH u)
  have hdiff : Finset.sum Finset.univ (fun i => Complex.normSq (y i) - Complex.normSq (x i)) = 0 := by
    have h1 : (Finset.sum Finset.univ (fun i => (y i - x i) * star (u i))).re = 0 := by
      rw [hsum, hzero]
    rw [← hre]
    exact h1
  have hfin : Finset.sum Finset.univ (fun i => Complex.normSq (y i))
      - Finset.sum Finset.univ (fun i => Complex.normSq (x i)) = 0 := by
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
