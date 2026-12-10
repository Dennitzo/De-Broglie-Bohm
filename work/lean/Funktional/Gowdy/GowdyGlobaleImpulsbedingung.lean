/-
Beweis: Gowdy-globale Impulsbedingung: Totalableitung über eine Periode, partielle Integration mit Lapse und der K-dot-Kern
Kapitel: 19
Baut auf: Funktional/Gowdy/GowdyFlaechenLapse; Funktional/Gowdy/GowdyBianchiSchliessung
Aussage: Für eine differenzierbare Funktion mit stetiger Ableitung und gleichen Werten bei 0 und 2π ist das Integral der Ableitung über [0,2π] null. Für lam, H mit punktweisen Ableitungen dlam, dH, stetigen dlam, dH und gleichen Werten von lam^2*H bei 0 und 2π gilt (lam^2*H)' = lam^2*dH + 2*lam*dlam*H, das Periodenintegral von lam^2*dH + 2*lam*dlam*H ist null, und das Periodenintegral von lam^2*dH ist das (-2)-fache des Periodenintegrals von lam*dlam*H.
-/

import Mathlib

noncomputable section

namespace GowdyGlobaleImpulsbedingung

/-- Totalableitung über eine Periode: das Integral der Ableitung einer differenzierbaren,
stetigen und 2π-periodischen Funktion über [0, 2π] ist null. -/
theorem totalableitung_periode (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hcont : Continuous (deriv f)) (hper : f (2 * Real.pi) = f 0) :
    ∫ θ in (0:ℝ)..2 * Real.pi, deriv f θ = 0 := by
  have hI : IntervalIntegrable (deriv f) MeasureTheory.volume 0 (2 * Real.pi) :=
    hcont.intervalIntegrable 0 (2 * Real.pi)
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) (2 * Real.pi), HasDerivAt f (deriv f x) x :=
    fun x _ => (hf x).hasDerivAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hI]
  simp [hper]

/-- Produktregel-Hilfe: (λ²·H)' = λ²·H' + 2λλ'H, aus den Punktableitungen λ', H'. -/
theorem produktregel_hilfe (lam H dlam dH : ℝ → ℝ)
    (hlam : ∀ θ, HasDerivAt lam (dlam θ) θ) (hH : ∀ θ, HasDerivAt H (dH θ) θ) :
    ∀ θ, HasDerivAt (fun s => lam s ^ 2 * H s)
      (lam θ ^ 2 * dH θ + 2 * lam θ * dlam θ * H θ) θ := by
  intro θ
  have hll : HasDerivAt (fun s => lam s * lam s) (dlam θ * lam θ + lam θ * dlam θ) θ :=
    (hlam θ).mul (hlam θ)
  have hllH : HasDerivAt (fun s => (lam s * lam s) * H s)
      ((dlam θ * lam θ + lam θ * dlam θ) * H θ + lam θ * lam θ * dH θ) θ :=
    hll.mul (hH θ)
  have hfun : (fun s => (lam s * lam s) * H s) = (fun s => lam s ^ 2 * H s) := by
    funext s
    ring
  have hderiv : ((dlam θ * lam θ + lam θ * dlam θ) * H θ + lam θ * lam θ * dH θ : ℝ)
      = lam θ ^ 2 * dH θ + 2 * lam θ * dlam θ * H θ := by ring
  rw [hfun] at hllH
  rw [hderiv] at hllH
  exact hllH

/-- Partielle Integration mit Lapse über eine Periode: oint λ²·H' = -2·oint λ·λ'·H.
Die Ableitungen λ' und H' werden als eigene Funktionen übergeben; Stetigkeit dieser
Ableitungen und Periodizität von λ²·H tragen die Rechnung. -/
theorem partielle_integration_lapse (lam H dlam dH : ℝ → ℝ)
    (hlam : ∀ θ, HasDerivAt lam (dlam θ) θ)
    (hH : ∀ θ, HasDerivAt H (dH θ) θ)
    (hcontdlam : Continuous dlam) (hcontdH : Continuous dH)
    (hper : lam (2 * Real.pi) ^ 2 * H (2 * Real.pi) = lam 0 ^ 2 * H 0) :
    ∫ θ in (0:ℝ)..2 * Real.pi, lam θ ^ 2 * dH θ
      = -2 * ∫ θ in (0:ℝ)..2 * Real.pi, lam θ * dlam θ * H θ := by
  have hlam_cont : Continuous lam :=
    continuous_iff_continuousAt.mpr (fun θ => (hlam θ).continuousAt)
  have hH_cont : Continuous H :=
    continuous_iff_continuousAt.mpr (fun θ => (hH θ).continuousAt)
  have hprod := produktregel_hilfe lam H dlam dH hlam hH
  -- Integrierbarkeit der Einzelteile
  have hI1 : IntervalIntegrable (fun θ => lam θ ^ 2 * dH θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hlam_cont.pow 2).mul hcontdH).intervalIntegrable 0 (2 * Real.pi)
  have hI2 : IntervalIntegrable (fun θ => 2 * lam θ * dlam θ * H θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_const.mul hlam_cont).mul hcontdlam |>.mul hH_cont).intervalIntegrable 0 (2 * Real.pi)
  -- Totalableitung (λ² H)' über Periode null
  have hsum : ∫ θ in (0:ℝ)..2 * Real.pi,
      (lam θ ^ 2 * dH θ + 2 * lam θ * dlam θ * H θ) = 0 := by
    have hI : IntervalIntegrable (fun θ => lam θ ^ 2 * dH θ + 2 * lam θ * dlam θ * H θ)
        MeasureTheory.volume 0 (2 * Real.pi) := hI1.add hI2
    have hsub : ∫ θ in (0:ℝ)..2 * Real.pi,
        (lam θ ^ 2 * dH θ + 2 * lam θ * dlam θ * H θ)
        = (fun s => lam s ^ 2 * H s) (2 * Real.pi) - (fun s => lam s ^ 2 * H s) 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hprod x) hI
    rw [hsub]
    simp only
    linarith [hper]
  -- Linearität: oint λ²H' + oint 2λλ'H = 0
  have hsplit : ∫ θ in (0:ℝ)..2 * Real.pi,
      (lam θ ^ 2 * dH θ + 2 * lam θ * dlam θ * H θ)
      = (∫ θ in (0:ℝ)..2 * Real.pi, lam θ ^ 2 * dH θ)
        + ∫ θ in (0:ℝ)..2 * Real.pi, 2 * lam θ * dlam θ * H θ :=
    intervalIntegral.integral_add hI1 hI2
  rw [hsplit] at hsum
  -- oint 2λλ'H = 2 * oint λλ'H
  have hI3 : IntervalIntegrable (fun θ => lam θ * dlam θ * H θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hlam_cont.mul hcontdlam).mul hH_cont).intervalIntegrable 0 (2 * Real.pi)
  have h2 : ∫ θ in (0:ℝ)..2 * Real.pi, 2 * lam θ * dlam θ * H θ
      = 2 * ∫ θ in (0:ℝ)..2 * Real.pi, lam θ * dlam θ * H θ := by
    have hfeq : (fun θ => 2 * lam θ * dlam θ * H θ) = (fun θ => (2 : ℝ) * (lam θ * dlam θ * H θ)) := by
      funext θ
      ring
    rw [hfeq, intervalIntegral.integral_const_mul]
  rw [h2] at hsum
  linarith

/-- K-dot-Kern: der in der Impulsbilanz mit Lapse auftretende Term
oint (λ²·H' + 2λλ'H) ist die Totalableitung (λ²H)' und damit über eine Periode null.
Die Zusammensetzung mit der Impulsbilanz zur Gleichung für die Zeitableitung von K
ist hier nicht formalisiert. -/
theorem k_dot_kern_null (lam H dlam dH : ℝ → ℝ)
    (hlam : ∀ θ, HasDerivAt lam (dlam θ) θ)
    (hH : ∀ θ, HasDerivAt H (dH θ) θ)
    (hcontdlam : Continuous dlam) (hcontdH : Continuous dH)
    (hper : lam (2 * Real.pi) ^ 2 * H (2 * Real.pi) = lam 0 ^ 2 * H 0) :
    ∫ θ in (0:ℝ)..2 * Real.pi, (lam θ ^ 2 * dH θ + 2 * lam θ * dlam θ * H θ) = 0 := by
  have hprod := produktregel_hilfe lam H dlam dH hlam hH
  have hlam_cont : Continuous lam :=
    continuous_iff_continuousAt.mpr (fun θ => (hlam θ).continuousAt)
  have hH_cont : Continuous H :=
    continuous_iff_continuousAt.mpr (fun θ => (hH θ).continuousAt)
  have hI1 : IntervalIntegrable (fun θ => lam θ ^ 2 * dH θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hlam_cont.pow 2).mul hcontdH).intervalIntegrable 0 (2 * Real.pi)
  have hI2 : IntervalIntegrable (fun θ => 2 * lam θ * dlam θ * H θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_const.mul hlam_cont).mul hcontdlam |>.mul hH_cont).intervalIntegrable 0 (2 * Real.pi)
  have hI : IntervalIntegrable (fun θ => lam θ ^ 2 * dH θ + 2 * lam θ * dlam θ * H θ)
      MeasureTheory.volume 0 (2 * Real.pi) := hI1.add hI2
  have hsub : ∫ θ in (0:ℝ)..2 * Real.pi,
      (lam θ ^ 2 * dH θ + 2 * lam θ * dlam θ * H θ)
      = (fun s => lam s ^ 2 * H s) (2 * Real.pi) - (fun s => lam s ^ 2 * H s) 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hprod x) hI
  rw [hsub]
  simp only
  linarith [hper]

end GowdyGlobaleImpulsbedingung

end