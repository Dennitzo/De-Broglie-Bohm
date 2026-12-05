import Mathlib

/-!
Kern der Polardarstellung (Phase 7).

Formalisiert werden drei Umrechnungsidentitäten zwischen den kartesischen
Komponenten `u, v` eines Zustands und seiner Polardarstellung `R, θ`:

  * die Ableitung des Betrags `sqrt (u^2 + v^2)`,
  * die Polarkernidentität `u * v' - v * u' = R^2 * θ'`,
  * und daraus die Stromidentität `μ * R^2 * (ħ * θ)' = μ * ħ * (u * v' - v * u')`.

Alle drei Sätze sind identitätsgleiche Aussagen der Differentialrechnung im
Eindimensionalen entross einer Parameterlinie. Sie sagen nichts über die
Existenz, die Eindeutigkeit oder die Regularität einer zugrunde liegenden
Lösung aus; die Existenz bleibt analytischer Inhalt (Cauchy-Kowalevski).
-/

namespace PolarKernel

/-- Ableitung des Betrags aus den kartesischen Komponenten: Ist
`u t₀ ^ 2 + v t₀ ^ 2 ≠ 0`, so ist `sqrt (u^2 + v^2)` an `t₀` differenzierbar
mit Ableitung `(u u' + v v') / sqrt (u^2 + v^2)`. -/
theorem hasDerivAt_sqrt_sum_squares {u v : ℝ → ℝ} {t₀ r₀ v₀ : ℝ}
    (hu : HasDerivAt u r₀ t₀) (hv : HasDerivAt v v₀ t₀)
    (hne : (0 : ℝ) ≠ u t₀ ^ 2 + v t₀ ^ 2) :
    HasDerivAt (fun t => Real.sqrt (u t ^ 2 + v t ^ 2))
      ((u t₀ * r₀ + v t₀ * v₀) / Real.sqrt (u t₀ ^ 2 + v t₀ ^ 2)) t₀ := by
  have hu2 : HasDerivAt (fun t => u t * u t) (r₀ * u t₀ + u t₀ * r₀) t₀ := hu.mul hu
  have hv2 : HasDerivAt (fun t => v t * v t) (v₀ * v t₀ + v t₀ * v₀) t₀ := hv.mul hv
  have hsum : HasDerivAt (fun t => u t ^ 2 + v t ^ 2)
      (r₀ * u t₀ + u t₀ * r₀ + (v₀ * v t₀ + v t₀ * v₀)) t₀ := by
    convert hu2.add hv2 using 1
    funext t
    ring
  convert (Real.hasDerivAt_sqrt hne).comp t₀ hsum using 1
  field_simp
  ring

/-- Polarkernidentität: Für `u = R cos θ` und `v = R sin θ` mit Ableitungen
`r₀` bzw. `θ₀` an `t₀` gilt `u * v' - v * u' = R^2 * θ'`. Damit ist die
Phasenableitung gerade die antisymmetrische Kombination der Komponenten, und
die Division durch `R^2` ist die einzig mögliche Umrechnung. -/
theorem polar_wronskian {R θ : ℝ → ℝ} {t₀ r₀ θ₀ : ℝ}
    (hR : HasDerivAt R r₀ t₀) (hθ : HasDerivAt θ θ₀ t₀) :
    let u := fun t => R t * Real.cos (θ t)
    let v := fun t => R t * Real.sin (θ t)
    u t₀ * deriv v t₀ - v t₀ * deriv u t₀ = R t₀ ^ 2 * θ₀ := by
  intro u v
  have hu : HasDerivAt u (r₀ * Real.cos (θ t₀) - R t₀ * Real.sin (θ t₀) * θ₀) t₀ := by
    convert hR.mul (hθ.cos) using 1
    ring
  have hv : HasDerivAt v (r₀ * Real.sin (θ t₀) + R t₀ * Real.cos (θ t₀) * θ₀) t₀ := by
    convert hR.mul (hθ.sin) using 1
    ring
  rw [hu.deriv, hv.deriv]
  linear_combination (Real.cos_sq_add_sin_sq (θ t₀)) * (R t₀ * R t₀ * θ₀)

/-- Stromidentität: Mit der Phase `S = ħ * θ` ist `μ * R^2 * S'` gleich
`μ * ħ * (u v' - v u')`. Das ist die im Manuskript benutzte Umrechnung des
Maßstroms von der Polar- in die Kartesischform; der Vorfaktor `ħ` sitzt genau
einmal. -/
theorem polar_measure_current (μ ħ : ℝ) {R θ : ℝ → ℝ} {t₀ r₀ θ₀ : ℝ}
    (hR : HasDerivAt R r₀ t₀) (hθ : HasDerivAt θ θ₀ t₀) :
    let u := fun t => R t * Real.cos (θ t)
    let v := fun t => R t * Real.sin (θ t)
    μ * R t₀ ^ 2 * (ħ * θ₀) = μ * ħ * (u t₀ * deriv v t₀ - v t₀ * deriv u t₀) := by
  intro u v
  have hkey := polar_wronskian (R := R) (θ := θ) (t₀ := t₀) (r₀ := r₀) (θ₀ := θ₀) hR hθ
  simp only [] at hkey
  linear_combination (μ * ħ) * hkey

/-- Positivität des Polkernnenners: Wo die Amplitude nach unten durch `R₀`
abgeschätzt ist, ist auch `u^2 + v^2` gleichmäßig positiv, und die
Umrechnungsformel der Phasenableitung ist damit überall auf diesem Gebiet
zulässig. -/
theorem amplit_bound_transfer (R₀ : ℝ) {u v : ℝ → ℝ} {t₀ : ℝ}
    (hR₀ : 0 < R₀) (hbound : R₀ ^ 2 ≤ u t₀ ^ 2 + v t₀ ^ 2) :
    0 < u t₀ ^ 2 + v t₀ ^ 2 := by
  nlinarith

end PolarKernel
