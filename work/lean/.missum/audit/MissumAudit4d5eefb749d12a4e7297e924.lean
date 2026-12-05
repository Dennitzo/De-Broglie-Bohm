import Lean
import Mathlib
/-
Beweis: Polarisiertes Gowdy-T3-Modell: Bianchi-Reduktion, Rückanschluss, Diffeomorphismenalgebra, Dichtegewichte und Klammerstruktur
Kapitel: 19
Baut auf: Funktional/Konform/KonformeImpulsconstraint; GeometrieFeld/FLRW/PotentialConstraint
Aussage: Für die gedruckten Dichten H und H_theta des polarisierten Gowdy-Modells gilt: homogene Felder löschen alle Gradiententerme und die Impulsconstraint, bei a=b=c ist H_theta genau dann -P'/3 + P alpha' + p phi', wenn P_a' = P'/3, H|_{a=b=c} ist keine Funktion von P allein und hat bei isotroper Aufteilung den kinetischen Term +kappa e^{-alpha} P^2/72 statt -beta e^{-3 alpha} P^2/2 aus Paragraph 7, die DeWitt-Form e^a diag(-1,1,1,kappa) ist nur für kappa=1/4 zur kinetischen Matrix von H proportional-invers; die von H_theta erzeugten Transformationen (delta a = xi a' + xi', delta b = xi b') schließen mit dem Kommutator eta xi' - xi eta', Kinetik e^{-a}P^2 und Potential e^a V(Phi) sind Dichten vom Gewicht 1, ein Gradiententerm e^{sigma a} b'^2 dagegen nur für sigma=-1 und e^{sigma a} a'^2 für kein sigma; jeder Sektor mit Kinetik (A/2) e^{sigma a} P^2 und Gradient (B/2) e^{upsilon a} q'^2 liefert in {H[N],H[M]} den Beitrag A B e^{(sigma+upsilon) a}(N M' - N' M) P q', so dass die gedruckten Koeffizienten keine Strukturfunktion e^{-2a} ergeben, die Gewichte sigma = upsilon = -1 mit A B = 1 dagegen genau e^{-2a}(N M' - N' M)(P_b b' + P_c c' + p_Phi Phi').
-/



/-!
Polarisiertes Gowdy-T3-Midisuperspace (Kapitel 19, unnummerierter Abschnitt).

Die Dichten werden punktweise als Funktionen der Feldwerte, Impulse und ersten
Ableitungen (Jets `a1 = a'` usw.) geschrieben. Die Aussagen über Transformationen,
Dichtegewichte und Klammern werden dagegen an tatsächlichen Funktionen des Winkels
mit `deriv` geführt. Eine Funktionalableitung über den Kreis und Randterme werden nicht
formalisiert: in der Klammer {H[N],H[M]} tragen nur die Ableitungsanteile der
Funktionalableitungen bei, ultralokale Anteile heben sich bei der Antisymmetrisierung
in (N,M) weg; dieser Schritt ist nicht formal geprüft.
-/

noncomputable section

open Real

namespace GowdyAlgebra

/-- Potential V(Phi) = m^2 Phi^2/2 + l Phi^4/24. -/
def pot (m l Φ : ℝ) : ℝ := m ^ 2 * Φ ^ 2 / 2 + l * Φ ^ 4 / 24

/-- Gedruckte Hamilton-Dichte; sie hängt nicht von b und c selbst ab. -/
def hamDichte (κ m l a Φ Pa Pb Pc pΦ a1 b1 c1 Φ1 : ℝ) : ℝ :=
  κ / 2 * exp (-a) * (-Pa ^ 2 / 4 + Pb ^ 2 / 4 + Pc ^ 2 / 4 + pΦ ^ 2)
    + exp a / (2 * κ) * (b1 ^ 2 + c1 ^ 2 + Φ1 ^ 2) + exp a * pot m l Φ
    + exp a / (2 * κ) * a1 ^ 2

/-- Gedruckte Impulsconstraint-Dichte. -/
def impDichte (Pa Pb Pc pΦ a1 b1 c1 Φ1 Pa1 : ℝ) : ℝ :=
  -Pa1 + Pa * a1 + Pb * b1 + Pc * c1 + pΦ * Φ1

/-- Bianchi-Reduktion: für theta-unabhängige Felder und Impulse fallen alle
Gradiententerme weg, H wird Bianchi I mit Skalarfeld, und die Impulsconstraint
verschwindet identisch. -/
theorem bianchi_reduktion (κ m l a Φ Pa Pb Pc pΦ : ℝ) :
    hamDichte κ m l a Φ Pa Pb Pc pΦ 0 0 0 0
        = κ / 2 * exp (-a) * (-Pa ^ 2 / 4 + Pb ^ 2 / 4 + Pc ^ 2 / 4 + pΦ ^ 2)
          + exp a * pot m l Φ
      ∧ impDichte Pa Pb Pc pΦ 0 0 0 0 0 = 0 := by
  constructor
  · unfold hamDichte; ring
  · unfold impDichte; ring

/-- Isotrope Einschränkung a=b=c=alpha der Impulsconstraint: sie ist
-P_a' + P alpha' + p phi' mit P = P_a+P_b+P_c. -/
theorem impuls_isotrop (Pa Pb Pc p α1 φ1 Pa1 : ℝ) :
    impDichte Pa Pb Pc p α1 α1 α1 φ1 Pa1 = -Pa1 + (Pa + Pb + Pc) * α1 + p * φ1 := by
  unfold impDichte; ring

/-- Die Form -P'/3 + P alpha' + p phi' aus Paragraph 19.6 entsteht genau dann,
wenn P_a' = P'/3 (etwa bei isotroper Aufteilung P_a = P/3). -/
theorem impuls_isotrop_iff (Pa Pb Pc p α1 φ1 Pa1 P1 : ℝ) :
    impDichte Pa Pb Pc p α1 α1 α1 φ1 Pa1
        = -P1 / 3 + (Pa + Pb + Pc) * α1 + p * φ1 ↔ Pa1 = P1 / 3 := by
  rw [impuls_isotrop]
  constructor
  · intro h; linarith
  · intro h; rw [h]; ring

/-- Bei a=b=c ist H keine Funktion von P = P_a+P_b+P_c allein: zwei Aufteilungen
derselben Summe geben verschiedene Werte. -/
theorem ham_nicht_durch_P_bestimmt (κ m l α φ p : ℝ) (hκ : κ ≠ 0) :
    hamDichte κ m l α φ 1 0 0 p 0 0 0 0 ≠ hamDichte κ m l α φ 0 1 0 p 0 0 0 0 := by
  unfold hamDichte
  intro h
  have he : exp (-α) > 0 := exp_pos _
  have : κ * exp (-α) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hκ h1
  · linarith

/-- Kinetischer Teil von Paragraph 7: (beta/2) e^{-3 alpha}(-p_alpha^2 + p_phi^2). -/
def kin7 (β α pα pφ : ℝ) : ℝ := β / 2 * exp (-3 * α) * (-pα ^ 2 + pφ ^ 2)

/-- Bei isotroper Aufteilung P_a=P_b=P_c=P/3 ist der kinetische Teil der gedruckten
Dichte kappa/2 e^{-alpha}(P^2/36 + p^2): positiv in P, während Paragraph 7 den
negativen Term -beta/2 e^{-3 alpha} P^2 hat. Für P ≠ 0, p = 0 stimmen die beiden
für keine Wahl von kappa, beta > 0 überein. -/
theorem rueckanschluss_vorzeichen (κ β m l α φ P : ℝ) (hκ : 0 < κ) (hβ : 0 < β)
    (hP : P ≠ 0) :
    hamDichte κ m l α φ (P / 3) (P / 3) (P / 3) 0 0 0 0 0 - exp α * pot m l φ
        = κ / 2 * exp (-α) * (P ^ 2 / 36)
      ∧ 0 < hamDichte κ m l α φ (P / 3) (P / 3) (P / 3) 0 0 0 0 0 - exp α * pot m l φ
      ∧ kin7 β α P 0 < 0 := by
  have hP2 : 0 < P ^ 2 := by positivity
  have h1 : hamDichte κ m l α φ (P / 3) (P / 3) (P / 3) 0 0 0 0 0 - exp α * pot m l φ
      = κ / 2 * exp (-α) * (P ^ 2 / 36) := by
    unfold hamDichte; ring
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]; positivity
  · unfold kin7
    have he : 0 < exp (-3 * α) := exp_pos _
    have : 0 < β / 2 * exp (-3 * α) * P ^ 2 := by positivity
    nlinarith

/-- Diagonale der DeWitt-Form e^a diag(-1,1,1,kappa) und der kinetischen Matrix
K mit H_kin = (1/2) K^{AB} P_A P_B der gedruckten Dichte:
K = kappa e^{-a} diag(-1/4, 1/4, 1/4, 1). Die Produkte G_AA K^AA sind kappa/4 für
a, b, c und kappa^2 für Phi; G ist also nie die Inverse von K, und proportional
zur Inversen nur für kappa = 1/4. -/
theorem dewitt_unvertraeglich (κ a : ℝ) (hκ : 0 < κ) :
    exp a * (-1) * (κ * exp (-a) * (-1 / 4)) = κ / 4
      ∧ exp a * 1 * (κ * exp (-a) * (1 / 4)) = κ / 4
      ∧ exp a * κ * (κ * exp (-a) * 1) = κ ^ 2
      ∧ ¬ (κ / 4 = 1 ∧ κ ^ 2 = 1)
      ∧ (κ / 4 = κ ^ 2 ↔ κ = 1 / 4) := by
  have hE : exp a * exp (-a) = 1 := by rw [← exp_add]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (κ / 4) * hE
  · linear_combination (κ / 4) * hE
  · linear_combination κ ^ 2 * hE
  · rintro ⟨h1, h2⟩
    have : κ = 4 := by linarith
    rw [this] at h2; norm_num at h2
  · constructor
    · intro h
      have : κ * (4 * κ - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · linarith
      · linarith
    · intro h; rw [h]; norm_num

/-- Endliche Dichtekorrektur: unter theta -> f(theta) mit f' > 0 und
a -> a o f + ln f' transformiert e^{2a} d theta^2 korrekt, e^{2(a o f + ln f')} = e^{2 a o f} f'^2. -/
theorem dichtekorrektur (x y : ℝ) (hy : 0 < y) :
    exp (2 * (x + log y)) = exp (2 * x) * y ^ 2 := by
  rw [mul_add, exp_add, show 2 * log y = log (y ^ 2) by rw [log_pow]; norm_num,
    exp_log (by positivity)]

/-- Kommutator der von D erzeugten Transformation delta_xi u = xi u' auf einem
skalaren Feld (b, c, Phi): eta (xi u')' - xi (eta u')' = (eta xi' - xi eta') u'. -/
theorem skalar_kommutator (ξ η u : ℝ → ℝ) (θ : ℝ) (hξ : DifferentiableAt ℝ ξ θ)
    (hη : DifferentiableAt ℝ η θ) (hu : DifferentiableAt ℝ (deriv u) θ) :
    η θ * deriv (fun s => ξ s * deriv u s) θ - ξ θ * deriv (fun s => η s * deriv u s) θ
      = (η θ * deriv ξ θ - ξ θ * deriv η θ) * deriv u θ := by
  rw [deriv_fun_mul hξ hu, deriv_fun_mul hη hu]; ring

/-- Kommutator der affinen Transformation delta_xi a = xi a' + xi' (Dichtekorrektur
des Feldes a): sie schließt mit derselben Funktion zeta = eta xi' - xi eta',
einschließlich des inhomogenen Terms zeta'. -/
theorem affin_kommutator (ξ η a : ℝ → ℝ) (θ : ℝ) (hξ : DifferentiableAt ℝ ξ θ)
    (hη : DifferentiableAt ℝ η θ) (hξ2 : DifferentiableAt ℝ (deriv ξ) θ)
    (hη2 : DifferentiableAt ℝ (deriv η) θ) (ha : DifferentiableAt ℝ (deriv a) θ) :
    η θ * deriv (fun s => ξ s * deriv a s + deriv ξ s) θ
        - ξ θ * deriv (fun s => η s * deriv a s + deriv η s) θ
      = (η θ * deriv ξ θ - ξ θ * deriv η θ) * deriv a θ
        + deriv (fun s => η s * deriv ξ s - ξ s * deriv η s) θ := by
  rw [deriv_fun_add (hξ.fun_mul ha) hξ2, deriv_fun_add (hη.fun_mul ha) hη2,
    deriv_fun_sub (hη.fun_mul hξ2) (hξ.fun_mul hη2), deriv_fun_mul hξ ha, deriv_fun_mul hη ha,
    deriv_fun_mul hη hξ2, deriv_fun_mul hξ hη2]
  ring

/-- Dichtegewicht eines Gradiententerms W = e^{sigma a} b'^2: die durch
delta a = xi a' + xi', delta b = xi b' induzierte Variation weicht von der totalen
Ableitung (xi W)' um (sigma+1) xi' e^{sigma a} b'^2 ab. Invariant (Dichte vom
Gewicht 1) ist der Term also nur für sigma = -1; der gedruckte Term e^a b'^2 hat
den Defekt 2 xi' e^a b'^2. -/
theorem gradient_gewicht (ξ a b : ℝ → ℝ) (σ θ : ℝ) (hξ : DifferentiableAt ℝ ξ θ)
    (ha : DifferentiableAt ℝ a θ) (hb : DifferentiableAt ℝ (deriv b) θ) :
    σ * exp (σ * a θ) * (ξ θ * deriv a θ + deriv ξ θ) * deriv b θ ^ 2
        + 2 * exp (σ * a θ) * deriv b θ * deriv (fun s => ξ s * deriv b s) θ
        - deriv (fun s => ξ s * (exp (σ * a s) * deriv b s ^ 2)) θ
      = (σ + 1) * deriv ξ θ * exp (σ * a θ) * deriv b θ ^ 2 := by
  have hE : HasDerivAt (fun s => exp (σ * a s)) (exp (σ * a θ) * (σ * deriv a θ)) θ :=
    (ha.hasDerivAt.const_mul σ).exp
  have hB : HasDerivAt (fun s => deriv b s ^ 2)
      (2 * deriv b θ * deriv (deriv b) θ) θ := by
    convert hb.hasDerivAt.fun_pow 2 using 1; ring
  rw [(hξ.hasDerivAt.fun_mul (hE.fun_mul hB)).deriv, (hξ.hasDerivAt.fun_mul hb.hasDerivAt).deriv]
  ring

/-- Der Gradiententerm von a ist für kein Gewicht eine Dichte: für
W = e^{sigma a} a'^2 bleibt (sigma+1) xi' e^{sigma a} a'^2 + 2 e^{sigma a} a' xi''. -/
theorem gradient_a_defekt (ξ a : ℝ → ℝ) (σ θ : ℝ) (hξ : DifferentiableAt ℝ ξ θ)
    (hξ2 : DifferentiableAt ℝ (deriv ξ) θ) (ha : DifferentiableAt ℝ a θ)
    (ha2 : DifferentiableAt ℝ (deriv a) θ) :
    σ * exp (σ * a θ) * (ξ θ * deriv a θ + deriv ξ θ) * deriv a θ ^ 2
        + 2 * exp (σ * a θ) * deriv a θ * deriv (fun s => ξ s * deriv a s + deriv ξ s) θ
        - deriv (fun s => ξ s * (exp (σ * a s) * deriv a s ^ 2)) θ
      = (σ + 1) * deriv ξ θ * exp (σ * a θ) * deriv a θ ^ 2
        + 2 * exp (σ * a θ) * deriv a θ * deriv (deriv ξ) θ := by
  have hE : HasDerivAt (fun s => exp (σ * a s)) (exp (σ * a θ) * (σ * deriv a θ)) θ :=
    (ha.hasDerivAt.const_mul σ).exp
  have hB : HasDerivAt (fun s => deriv a s ^ 2)
      (2 * deriv a θ * deriv (deriv a) θ) θ := by
    convert ha2.hasDerivAt.fun_pow 2 using 1; ring
  rw [(hξ.hasDerivAt.fun_mul (hE.fun_mul hB)).deriv,
    ((hξ.hasDerivAt.fun_mul ha2.hasDerivAt).fun_add hξ2.hasDerivAt).deriv]
  ring

/-- Die Kinetik e^{-a} P^2 ist eine Dichte vom Gewicht 1: mit delta a = xi a' + xi'
und delta P = (xi P)' ist ihre Variation exakt die totale Ableitung (xi e^{-a} P^2)'. -/
theorem kinetik_dichte (ξ a P : ℝ → ℝ) (θ : ℝ) (hξ : DifferentiableAt ℝ ξ θ)
    (ha : DifferentiableAt ℝ a θ) (hP : DifferentiableAt ℝ P θ) :
    -exp (-a θ) * (ξ θ * deriv a θ + deriv ξ θ) * P θ ^ 2
        + 2 * exp (-a θ) * P θ * deriv (fun s => ξ s * P s) θ
      = deriv (fun s => ξ s * (exp (-a s) * P s ^ 2)) θ := by
  have hE : HasDerivAt (fun s => exp (-a s)) (exp (-a θ) * (-deriv a θ)) θ :=
    ha.hasDerivAt.neg.exp
  have hB : HasDerivAt (fun s => P s ^ 2) (2 * P θ * deriv P θ) θ := by
    convert hP.hasDerivAt.fun_pow 2 using 1; ring
  rw [(hξ.hasDerivAt.fun_mul (hE.fun_mul hB)).deriv, (hξ.hasDerivAt.fun_mul hP.hasDerivAt).deriv]
  ring

/-- Das Potential e^a U(Phi) ist eine Dichte vom Gewicht 1: mit delta a = xi a' + xi'
und delta Phi = xi Phi' ist seine Variation die totale Ableitung (xi e^a U(Phi))'. -/
theorem potential_dichte (ξ a Φ U : ℝ → ℝ) (θ : ℝ) (hξ : DifferentiableAt ℝ ξ θ)
    (ha : DifferentiableAt ℝ a θ) (hΦ : DifferentiableAt ℝ Φ θ)
    (hU : DifferentiableAt ℝ U (Φ θ)) :
    exp (a θ) * (ξ θ * deriv a θ + deriv ξ θ) * U (Φ θ)
        + exp (a θ) * deriv U (Φ θ) * (ξ θ * deriv Φ θ)
      = deriv (fun s => ξ s * (exp (a s) * U (Φ s))) θ := by
  have hE : HasDerivAt (fun s => exp (a s)) (exp (a θ) * deriv a θ) θ :=
    ha.hasDerivAt.exp
  have hV : HasDerivAt (fun s => U (Φ s)) (deriv U (Φ θ) * deriv Φ θ) θ :=
    hU.hasDerivAt.comp θ hΦ.hasDerivAt
  rw [(hξ.hasDerivAt.fun_mul (hE.fun_mul hV)).deriv]
  ring

/-- Kern der Klammer {H[N],H[M]}: N (M g)' - M (N g)' = (N M' - N' M) g. -/
theorem klammer_kern (N M g : ℝ → ℝ) (θ : ℝ) (hN : DifferentiableAt ℝ N θ)
    (hM : DifferentiableAt ℝ M θ) (hg : DifferentiableAt ℝ g θ) :
    N θ * deriv (fun s => M s * g s) θ - M θ * deriv (fun s => N s * g s) θ
      = (N θ * deriv M θ - deriv N θ * M θ) * g θ := by
  rw [deriv_fun_mul hM hg, deriv_fun_mul hN hg]; ring

/-- Ein Sektor mit Kinetik (A/2) e^{sigma a} P^2 und Gradient (B/2) e^{upsilon a} q'^2:
die Ableitungsanteile der Funktionalableitungen, delta H[N]/delta P = N A e^{sigma a} P
und -(N B e^{upsilon a} q')', ergeben in {H[N],H[M]} den Integranden
A B e^{(sigma+upsilon) a}(N M' - N' M) P q'. -/
theorem sektor_klammer (N M a P q : ℝ → ℝ) (A B σ υ θ : ℝ)
    (hN : DifferentiableAt ℝ N θ) (hM : DifferentiableAt ℝ M θ)
    (ha : DifferentiableAt ℝ a θ) (hq : DifferentiableAt ℝ (deriv q) θ) :
    A * exp (σ * a θ) * P θ
        * (N θ * deriv (fun s => M s * (B * exp (υ * a s) * deriv q s)) θ
          - M θ * deriv (fun s => N s * (B * exp (υ * a s) * deriv q s)) θ)
      = A * B * exp ((σ + υ) * a θ) * (N θ * deriv M θ - deriv N θ * M θ)
        * (P θ * deriv q θ) := by
  have hg : DifferentiableAt ℝ (fun s => B * exp (υ * a s) * deriv q s) θ :=
    (((ha.const_mul υ).exp).const_mul B).mul hq
  rw [klammer_kern N M _ θ hN hM hg, add_mul, exp_add]
  ring

/-- Gedruckte Koeffizienten: a-Sektor A = -kappa/4, b- und c-Sektor A = kappa/4,
Phi-Sektor A = kappa, alle mit sigma = -1, B = 1/kappa, upsilon = +1. Die
Klammerfaktoren A B e^{(sigma+upsilon)a} sind -1/4, 1/4, 1/4, 1 und hängen nicht von
a ab: es entsteht keine Strukturfunktion e^{-2a}. -/
theorem gedruckte_klammerfaktoren (κ a : ℝ) (hκ : κ ≠ 0) :
    -κ / 4 * (1 / κ) * exp ((-1 + 1) * a) = -1 / 4
      ∧ κ / 4 * (1 / κ) * exp ((-1 + 1) * a) = 1 / 4
      ∧ κ * (1 / κ) * exp ((-1 + 1) * a) = 1 := by
  have h0 : exp ((-1 + 1) * a) = 1 := by norm_num
  rw [h0]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- Die aus den gedruckten Koeffizienten entstehende Kombination
-P_a a'/4 + P_b b'/4 + P_c c'/4 + p_Phi Phi' ist für keine Funktion f(a) gleich
f(a) H_theta; insbesondere nicht e^{-2a} H_theta. -/
theorem keine_strukturfunktion :
    ¬ ∃ f : ℝ → ℝ, ∀ a Pa Pb Pc pΦ a1 b1 c1 Φ1 Pa1 : ℝ,
      -Pa * a1 / 4 + Pb * b1 / 4 + Pc * c1 / 4 + pΦ * Φ1
        = f a * impDichte Pa Pb Pc pΦ a1 b1 c1 Φ1 Pa1 := by
  rintro ⟨f, hf⟩
  have h1 := hf 0 0 1 0 0 0 1 0 0 0
  have h2 := hf 0 0 0 0 1 0 0 0 1 0
  unfold impDichte at h1 h2
  norm_num at h1 h2
  linarith

/-- Mit den Gewichten sigma = upsilon = -1 und A B = 1 in den Sektoren b, c, Phi
(Kinetik kappa/2 e^{-a} P^2, Gradient e^{-a} q'^2/(2 kappa)) ergeben die
Ableitungsanteile genau e^{-2a}(N M' - N' M)(P_b b' + P_c c' + p_Phi Phi'): die
Strukturfunktion e^{-2a} entsteht. -/
theorem klammer_strukturfunktion (N M a Pb Pc pΦ b c Φ : ℝ → ℝ) (κ θ : ℝ) (hκ : κ ≠ 0)
    (hN : DifferentiableAt ℝ N θ) (hM : DifferentiableAt ℝ M θ)
    (ha : DifferentiableAt ℝ a θ) (hb : DifferentiableAt ℝ (deriv b) θ)
    (hc : DifferentiableAt ℝ (deriv c) θ) (hΦ : DifferentiableAt ℝ (deriv Φ) θ) :
    κ * exp (-1 * a θ) * Pb θ
        * (N θ * deriv (fun s => M s * (1 / κ * exp (-1 * a s) * deriv b s)) θ
          - M θ * deriv (fun s => N s * (1 / κ * exp (-1 * a s) * deriv b s)) θ)
      + κ * exp (-1 * a θ) * Pc θ
        * (N θ * deriv (fun s => M s * (1 / κ * exp (-1 * a s) * deriv c s)) θ
          - M θ * deriv (fun s => N s * (1 / κ * exp (-1 * a s) * deriv c s)) θ)
      + κ * exp (-1 * a θ) * pΦ θ
        * (N θ * deriv (fun s => M s * (1 / κ * exp (-1 * a s) * deriv Φ s)) θ
          - M θ * deriv (fun s => N s * (1 / κ * exp (-1 * a s) * deriv Φ s)) θ)
      = exp (-2 * a θ) * (N θ * deriv M θ - deriv N θ * M θ)
        * (Pb θ * deriv b θ + Pc θ * deriv c θ + pΦ θ * deriv Φ θ) := by
  rw [sektor_klammer N M a Pb b κ (1 / κ) (-1) (-1) θ hN hM ha hb,
    sektor_klammer N M a Pc c κ (1 / κ) (-1) (-1) θ hN hM ha hc,
    sektor_klammer N M a pΦ Φ κ (1 / κ) (-1) (-1) θ hN hM ha hΦ]
  have h2 : (-1 + -1) * a θ = -2 * a θ := by ring
  rw [h2]
  field_simp

end GowdyAlgebra

end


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
