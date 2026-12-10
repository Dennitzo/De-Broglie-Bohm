/-
Beweis: AVTD-Asymptotik der Bohmschen Bahnen im Einzeit-Gowdy-Träger
Kapitel: 24
Baut auf: keine
Aussage: Haben zwei reelle Funktionen auf der ganzen Zahlengeraden bei jedem Punkt die Ableitung c mal ihr eigener Wert und ist die zweite dort nullstellenfrei, so ist ihr Quotient konstant; ist dieser Quotient gleich xi und strebt die zweite Funktion geteilt durch eine Vergleichsfunktion gegen s, so strebt die erste geteilt durch dieselbe Vergleichsfunktion gegen xi mal s; eine additive, nur von der Zeit abhängige Phase ändert die Ortsableitung der Phase nicht.
-/

import Mathlib

/-!
AVTD-Asymptotik der Bohmschen Bahnen (Kapitel 24). Für eine Gauß-Mode mit Breite
sigma und Bahn x gilt sigma' = c sigma und x' = c x mit demselben c; daraus folgt die
Konstanz von x/sigma. Strebt sigma/L gegen s, so strebt x/L gegen xi s. Der dritte Satz
hält fest, dass der Phasenfaktor der Wellenfunktion, der nicht von x abhängt, das
Bohmsche Geschwindigkeitsfeld nicht verändert.

Die Konstanzaussage ist für Funktionen auf ganz R formuliert. Für den Gowdy-Träger wird
sie auf das Intervall t > 0 eingeschränkt, auf dem die Ableitungsidentität gilt; die
Einschränkung ist zulässig, weil die Identität dort für jeden Punkt vorausgesetzt ist
und die Fortsetzung außerhalb des Intervalls die Werte im Inneren nicht ändert.
-/

open Filter

noncomputable section

namespace EinzeitAsymptotik

/-- **Quotientenkonstanz.** Haben x und sigma bei jedem t die Ableitung c mal x t
beziehungsweise c mal sigma t und ist sigma nirgends null, so nimmt x/sigma nur einen
Wert an. -/
theorem quotient_konstant (x σ : ℝ → ℝ) (c : ℝ)
    (hx : ∀ t, HasDerivAt x (c * x t) t)
    (hσ : ∀ t, HasDerivAt σ (c * σ t) t)
    (hne : ∀ t, σ t ≠ 0) :
    ∀ a b, x a / σ a = x b / σ b := by
  have hderiv : ∀ t, HasDerivAt (fun u => x u / σ u) 0 t := by
    intro t
    have h := (hx t).div (hσ t) (hne t)
    convert h using 1
    ring
  have hdiff : Differentiable ℝ (fun u => x u / σ u) := fun t => (hderiv t).differentiableAt
  have hzero : ∀ t, deriv (fun u => x u / σ u) t = 0 := fun t => (hderiv t).deriv
  exact is_const_of_deriv_eq_zero hdiff hzero

/-- **Grenzwert der skalierten Bahn.** Ist x punktweise gleich xi mal sigma und strebt
sigma geteilt durch eine Vergleichsfunktion L gegen s, so strebt x geteilt durch L
gegen xi mal s. -/
theorem grenzwert_skaliert (x σ L : ℝ → ℝ) (ξ s : ℝ) (l : Filter ℝ)
    (hx : ∀ t, x t = ξ * σ t)
    (h : Tendsto (fun t => σ t / L t) l (nhds s)) :
    Tendsto (fun t => x t / L t) l (nhds (ξ * s)) := by
  have hfun : (fun t => x t / L t) = fun t => ξ * (σ t / L t) := by
    funext t
    rw [hx t]
    ring
  rw [hfun]
  exact h.const_mul ξ

/-- **Reine Zeitphase.** Eine additive Konstante, die nicht von der Ortsvariablen
abhängt, ändert die Ortsableitung nicht; der Phasenfaktor der Wellenfunktion trägt
daher nichts zum Bohmschen Geschwindigkeitsfeld bei. -/
theorem konstante_phase_ortsfrei (S : ℝ → ℝ) (c x : ℝ) :
    deriv (fun y => S y + c) x = deriv S x := by
  simp

end EinzeitAsymptotik
