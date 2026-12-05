import Lean
import Mathlib
/-
Beweis: Führung mit Eichpotential, Nichteindeutigkeit und Äquivarianz auf einem Konfigurationsraum mit Volumendichte (Satz 3)
Kapitel: 22
Baut auf: Basis/Gleichgewicht/Aequivarianz; GeometrieFeld/Quantenstruktur/FuehrungsgraphErhaltung; Funktional/Synthese/KovarianteStromidentitaet
Aussage: Für C(q,p) = (1/2) G^{AB}(p_A - a_A)(p_B - a_B) + U mit symmetrischem G ist dC/dp_A = G^{AB}(p_B - a_B), die Führung N G^{AB}(d_B S - a_B) ist also auf dem Graphen p = dS die Hamilton-Geschwindigkeit; mit der Divergenz nabla_A X^A = mu^{-1} d_A(mu X^A) gilt für beliebige f, rho, v die Produktidentität d_tau(f rho) + nabla_A(f rho v^A) = rho (d_tau + v^A d_A) f + f (d_tau rho + nabla_A(rho v^A)); ein divergenzfreies w ändert die Kontinuitätsgleichung von rho (v + w/rho) nicht; werden die Ensembledichte und |Psi|^2 > 0 entlang einer geführten Bahn auf einem offenen Intervall transportiert, so ist f = rho/|Psi|^2 dort konstant, und aus rho = |Psi|^2 zu einem Zeitpunkt folgt rho = |Psi|^2 auf dem ganzen Intervall.
-/



/-!
Punktweise Fassung von Satz 3 in Kapitel 22 und der Führungsregel aus §22.4. Die Ableitungen
`d_A(mu rho v^A)` werden als Jets übergeben; `transport_hasDerivAt` zeigt die Produktregel,
mit der `d_A(mu f rho v^A) = mu rho v^A d_A f + f d_A(mu rho v^A)` entsteht. Die globale
Existenz der Bahnen in einem knotenfreien Gebiet ist nicht Gegenstand dieser Datei.
-/

namespace KovarianteAequivarianz

noncomputable section

variable {n : ℕ}

/-- Klassische Constraintfunktion mit Eichpotential. -/
def cgauge (G : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (U : ℝ) (p : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ B, ∑ C, G B C * (p B - a B) * (p C - a C) + U

/-- **Hamilton-Geschwindigkeit:** `d/ds C(q, p + s e_A)` bei `s = 0` ist `G^{AB}(p_B - a_B)`. -/
theorem momentum_derivative (G : Fin n → Fin n → ℝ) (hG : ∀ A B, G A B = G B A)
    (a : Fin n → ℝ) (U : ℝ) (p : Fin n → ℝ) (A : Fin n) :
    HasDerivAt (fun s : ℝ => cgauge G a U (fun B => p B + s * (Pi.single A (1 : ℝ) : Fin n → ℝ) B))
      (∑ B, G A B * (p B - a B)) 0 := by
  set δ : Fin n → ℝ := Pi.single A (1 : ℝ) with hδ
  have hterm : ∀ B ∈ (Finset.univ : Finset (Fin n)), ∀ C ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun s : ℝ => G B C * (p B + s * δ B - a B) * (p C + s * δ C - a C))
        (G B C * (δ B * (p C - a C) + (p B - a B) * δ C)) 0 := by
    intro B _ C _
    have h1 : HasDerivAt (fun s : ℝ => p B + s * δ B - a B) (δ B) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (δ B)).const_add (p B)).sub_const (a B)
    have h2 : HasDerivAt (fun s : ℝ => p C + s * δ C - a C) (δ C) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (δ C)).const_add (p C)).sub_const (a C)
    have h := (h1.const_mul (G B C)).mul h2
    convert h using 1
    simp
    ring
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ B, ∑ C, G B C * (p B + s * δ B - a B) * (p C + s * δ C - a C))
      (∑ B, ∑ C, G B C * (δ B * (p C - a C) + (p B - a B) * δ C)) 0 :=
    HasDerivAt.fun_sum (fun B hB => HasDerivAt.fun_sum (hterm B hB))
  have hfull := (hsum.const_mul (1 / 2 : ℝ)).add_const U
  unfold cgauge
  convert hfull using 1
  have e1 : ∑ B, ∑ C, G B C * (δ B * (p C - a C)) = ∑ C, G A C * (p C - a C) := by
    rw [Finset.sum_eq_single A]
    · refine Finset.sum_congr rfl (fun C _ => ?_)
      simp [hδ]
    · intro B _ hB
      refine Finset.sum_eq_zero (fun C _ => ?_)
      simp [hδ, hB]
    · intro h
      exact absurd (Finset.mem_univ A) h
  have e2 : ∑ B, ∑ C, G B C * ((p B - a B) * δ C) = ∑ B, G A B * (p B - a B) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single A]
    · refine Finset.sum_congr rfl (fun B _ => ?_)
      simp [hδ, hG B A]
    · intro C _ hC
      refine Finset.sum_eq_zero (fun B _ => ?_)
      simp [hδ, hC]
    · intro h
      exact absurd (Finset.mem_univ A) h
  have e3 : ∑ B, ∑ C, G B C * (δ B * (p C - a C) + (p B - a B) * δ C)
      = ∑ B, ∑ C, G B C * (δ B * (p C - a C)) + ∑ B, ∑ C, G B C * ((p B - a B) * δ C) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun C _ => by ring)
  rw [e3, e1, e2]
  ring

/-- Transportresiduum `d_tau X + mu^{-1} Sum_A d_A(mu X v^A)` mit gegebenem Jet
`dX A = d_A(mu X v^A)`. -/
def residual (μ Xt : ℝ) (dX : Fin n → ℝ) : ℝ := Xt + (∑ A, dX A) / μ

/-- **Produktidentität (T3.1):** `d_tau(f rho) + nabla(f rho v)
= rho (d_tau f + v^A d_A f) + f (d_tau rho + nabla(rho v))`, wobei
`d_A(mu f rho v^A) = mu rho v^A d_A f + f d_A(mu rho v^A)`. -/
theorem product_identity (μ ρ ρt f ft : ℝ) (hμ : μ ≠ 0) (v df dρv : Fin n → ℝ) :
    residual μ (ft * ρ + f * ρt) (fun A => μ * ρ * v A * df A + f * dρv A)
      = ρ * (ft + ∑ A, v A * df A) + f * residual μ ρt dρv := by
  unfold residual
  rw [Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_mul, Finset.mul_sum]
  field_simp
  rw [Finset.sum_div]
  simp only [Finset.mul_sum, Finset.sum_mul]
  field_simp
  have : ∑ i, μ * ρ * v i * df i = ∑ i, ρ * (v i * df i) * μ := by
    refine Finset.sum_congr rfl (fun A _ => ?_)
    ring
  rw [this]
  ring

/-- Brücke: Produktregel für `mu f rho v^A = f (mu rho v^A)` entlang der Koordinatenlinie `A`. -/
theorem transport_hasDerivAt (f X : ℝ → ℝ) (t dfA dXA : ℝ) (hf : HasDerivAt f dfA t)
    (hX : HasDerivAt X dXA t) :
    HasDerivAt (fun y => f y * X y) (X t * dfA + f t * dXA) t := by
  convert hf.mul hX using 1
  ring

/-- **Nichteindeutigkeit (T3.2):** Für `rho ≠ 0` ist `rho (v + w/rho) = rho v + w`; die Ableitung
`d_A(mu rho (v^A + w^A/rho))` ist daher `d_A(mu rho v^A) + d_A(mu w^A)`, und bei divergenzfreiem
`w` bleibt das Transportresiduum unverändert. -/
theorem nonunique_hasDerivAt (μ ρ v w : ℝ → ℝ) (t d1 d2 : ℝ) (hρ : ∀ y, ρ y ≠ 0)
    (h1 : HasDerivAt (fun y => μ y * ρ y * v y) d1 t) (h2 : HasDerivAt (fun y => μ y * w y) d2 t) :
    HasDerivAt (fun y => μ y * ρ y * (v y + w y / ρ y)) (d1 + d2) t := by
  have e : (fun y => μ y * ρ y * (v y + w y / ρ y)) = fun y => μ y * ρ y * v y + μ y * w y := by
    funext y
    field_simp [hρ y]
  rw [e]
  exact h1.add h2

theorem nonunique_residual (μ ρt : ℝ) (dρv dw : Fin n → ℝ) (hw : ∑ A, dw A = 0) :
    residual μ ρt (fun A => dρv A + dw A) = residual μ ρt dρv := by
  unfold residual
  rw [Finset.sum_add_distrib, hw, add_zero]

/-- Punktweiser Kern von Satz 3: Werden `rho_ens = f |Psi|^2` und `|Psi|^2 > 0` transportiert, so
verschwindet die materielle Ableitung von `f`. -/
theorem material_derivative_zero (μ ρ ρt f ft : ℝ) (hμ : μ ≠ 0) (hρ : 0 < ρ)
    (v df dρv : Fin n → ℝ)
    (hens : residual μ (ft * ρ + f * ρt) (fun A => μ * ρ * v A * df A + f * dρv A) = 0)
    (hpsi : residual μ ρt dρv = 0) :
    ft + ∑ A, v A * df A = 0 := by
  rw [product_identity μ ρ ρt f ft hμ v df dρv, hpsi, mul_zero, add_zero] at hens
  exact (mul_eq_zero.mp hens).resolve_left hρ.ne'

/-- **Satz 3 (Äquivarianz):** Entlang einer geführten Bahn auf `(a, b)` habe `phi(tau) = f(q(tau),
tau)` die materielle Ableitung als Ableitung, und an jedem Bahnpunkt seien Ensembledichte und
`|Psi|^2 > 0` transportiert. Dann ist `f` entlang der Bahn konstant. -/
theorem equivariance_along_path (μ ρ ρt f ft φ : ℝ → ℝ) (v df dρv : ℝ → Fin n → ℝ)
    (a b t0 t : ℝ) (hμ : ∀ s ∈ Set.Ioo a b, μ s ≠ 0) (hρ : ∀ s ∈ Set.Ioo a b, 0 < ρ s)
    (hφ : ∀ s ∈ Set.Ioo a b, HasDerivAt φ (ft s + ∑ A, v s A * df s A) s)
    (hens : ∀ s ∈ Set.Ioo a b, residual (μ s) (ft s * ρ s + f s * ρt s)
      (fun A => μ s * ρ s * v s A * df s A + f s * dρv s A) = 0)
    (hpsi : ∀ s ∈ Set.Ioo a b, residual (μ s) (ρt s) (dρv s) = 0)
    (ht0 : t0 ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) :
    φ t = φ t0 := by
  have hd : ∀ s ∈ Set.Ioo a b, HasDerivAt φ 0 s := by
    intro s hs
    have h0 := material_derivative_zero (μ s) (ρ s) (ρt s) (f s) (ft s) (hμ s hs) (hρ s hs)
      (v s) (df s) (dρv s) (hens s hs) (hpsi s hs)
    rw [← h0]
    exact hφ s hs
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht ht0

/-- Folgerung: Ist `rho_ens = |Psi|^2` zu einem Zeitpunkt (`f = 1`), so gilt es auf dem ganzen
Intervall entlang der Bahn. -/
theorem equilibrium_preserved (μ ρ ρt f ft φ : ℝ → ℝ) (v df dρv : ℝ → Fin n → ℝ)
    (a b t0 t : ℝ) (hμ : ∀ s ∈ Set.Ioo a b, μ s ≠ 0) (hρ : ∀ s ∈ Set.Ioo a b, 0 < ρ s)
    (hφ : ∀ s ∈ Set.Ioo a b, HasDerivAt φ (ft s + ∑ A, v s A * df s A) s)
    (hens : ∀ s ∈ Set.Ioo a b, residual (μ s) (ft s * ρ s + f s * ρt s)
      (fun A => μ s * ρ s * v s A * df s A + f s * dρv s A) = 0)
    (hpsi : ∀ s ∈ Set.Ioo a b, residual (μ s) (ρt s) (dρv s) = 0)
    (ht0 : t0 ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) (hinit : φ t0 = 1) :
    φ t = 1 := by
  rw [equivariance_along_path μ ρ ρt f ft φ v df dρv a b t0 t hμ hρ hφ hens hpsi ht0 ht, hinit]

end

end KovarianteAequivarianz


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
