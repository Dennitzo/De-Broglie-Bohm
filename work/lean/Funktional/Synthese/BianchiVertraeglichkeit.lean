/-
Beweis: Bianchi-Vertraeglichkeit fuer die verallgemeinerte Bohmsche Rueckwirkung
Kapitel: 22
Baut auf: keine
Aussage: Fuer lineare Divergenz gilt aus G = kappa (Tc+TQ) und div G=0 und div Tc = -F notwendig div TQ = F und hinreichend div (kappa (Tc+TQ))=0
-/

import Mathlib

noncomputable section

namespace BianchiVertraeglichkeit

theorem satz9_notwendig {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (divOp : V →ₗ[ℝ] W) (G Tc TQ : V) (F : W) (kappa : ℝ) (hk : kappa ≠ 0)
    (hG : divOp G = 0) (hTc : divOp Tc = -F) (hEq : G = kappa • (Tc + TQ)) :
    divOp TQ = F := by
  have h1 : divOp G = kappa • (divOp Tc + divOp TQ) := by
    calc divOp G = divOp (kappa • (Tc + TQ)) := by rw [hEq]
      _ = kappa • divOp (Tc + TQ) := by rw [map_smul]
      _ = kappa • (divOp Tc + divOp TQ) := by rw [map_add]
  rw [hG, hTc] at h1
  have h2 : kappa • (-F + divOp TQ) = 0 := h1.symm
  have h3 : -F + divOp TQ = 0 := (smul_eq_zero.mp h2).resolve_left hk
  calc divOp TQ = (-F + divOp TQ) + F := by abel
    _ = 0 + F := by rw [h3]
    _ = F := by abel

theorem satz9_hinreichend {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (divOp : V →ₗ[ℝ] W) (Tc TQ : V) (F : W) (kappa : ℝ)
    (hTc : divOp Tc = -F) (hTQ : divOp TQ = F) :
    divOp (kappa • (Tc + TQ)) = 0 := by
  rw [map_smul, map_add, hTc, hTQ]
  simp

end BianchiVertraeglichkeit

end
