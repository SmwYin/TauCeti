/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.CyclicAction
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Naive
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Geometric fibres of the forgetful map from simultaneous level structures

Generators of a fixed cyclic subgroup of invertible order over a field differ by a
unique diamond operator. Over a separably closed field the choices of a generator
and a level-three basis together form one orbit under simultaneous change of level.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  MonObj Matrix

namespace TauCeti.AlgebraicGeometry.ModuliProblem

/-- Two elements of order `N`, one a power of the other, differ by the power of a unique unit
modulo `N`. -/
private theorem existsUnique_unit_zpow_eq {G : Type*} [Group G] {N k : ℕ} {P R : G}
    (hP : orderOf P = N) (hR : orderOf R = N) (hN : N ≠ 0) (hk : R = P ^ k) :
    ∃! u : (ZMod N)ˣ, P ^ (u.val.cast : ℤ) = R := by
  have key (m n : ℤ) : P ^ m = P ^ n ↔ (m : ZMod N) = n := by
    rw [zpow_eq_zpow_iff_modEq, hP, ZMod.intCast_eq_intCast_iff]
  have hc : k.Coprime N := by
    have h : orderOf (P ^ k) = orderOf P / (orderOf P).gcd k :=
      (orderOf_pos_iff.mp (by lia)).orderOf_pow ..
    rw [← hk, hP, hR, eq_comm, Nat.div_eq_self] at h
    exact (Nat.gcd_comm _ _).trans (h.resolve_left hN)
  refine ⟨ZMod.unitOfCoprime k hc, ?_, fun u hu ↦ Units.ext ?_⟩
  · change P ^ ((ZMod.unitOfCoprime k hc).val.cast : ℤ) = R
    rw [hk, ← zpow_natCast, key]
    simp
  · rw [hk, ← zpow_natCast, key] at hu
    simpa using hu

variable {K : Type u} [Field K] {B : Scheme.{u}} {N : ℕ}
    (b : Spec (.of K) ⟶ B) (E : EllipticCurveGeom (Spec (.of K)))

/-- Over a field in which the level is invertible, the generators of a fixed cyclic subgroup
differ by a unique diamond operator. -/
theorem existsUnique_unit_gammaOne (hN : (N : K) ≠ 0)
    (a c : (gammaOne B N).obj (op (⟨_, b, E⟩ : EllObj B)))
    (h : (gammaOneToGammaZero B N).app _ a = (gammaOneToGammaZero B N).app _ c) :
    ∃! u : (ZMod N)ˣ, (gammaOneDiamondHom u).app _ a = c := by
  let X : EllObj B := ⟨_, b, E⟩
  let P := (gammaOneEquiv X a).val
  let R := (gammaOneEquiv X c).val
  have hN₀ : N ≠ 0 := fun h0 ↦ hN (by simp [h0])
  have hD : E.multiplesDivisor P N = E.multiplesDivisor R N :=
    (gammaZeroEquiv_gammaOneToGammaZero_app X a).symm.trans
      ((congrArg (fun z ↦ (gammaZeroEquiv X z).val) h).trans
        (gammaZeroEquiv_gammaOneToGammaZero_app X c))
  let p : Spec (.of K) := IsLocalRing.closedPoint K
  have hR : R.left p ∈ ((E.multiplesDivisor P N).support : Set E.carrier) := by
    rw [hD, EllipticCurveGeom.coe_support_multiplesDivisor]
    simp only [Set.mem_iUnion]
    exact ⟨0, Nat.pos_of_ne_zero hN₀, p, by simp⟩
  obtain ⟨k, _, hk⟩ := EllipticCurveGeom.exists_eq_pow_of_mem_support_multiplesDivisor R p hR
  have hu := existsUnique_unit_zpow_eq ((gammaOneEquiv X a).property.orderOf_eq hN)
    ((gammaOneEquiv X c).property.orderOf_eq hN) hN₀ hk
  refine (existsUnique_congr fun u ↦ ?_).mp hu
  rw [← (gammaOneEquiv X).injective.eq_iff, Subtype.ext_iff, gammaOneEquiv_gammaOneDiamondHom_app]

/-- Over a separably closed field, changing the generator and the level-three basis
acts transitively on the choices above a fixed embedded cyclic subgroup. -/
theorem exists_changeLevel_of_same_cyclic [IsSepClosed K] (hN : (N : K) ≠ 0)
    (a c : (gammaOne B N ⊗ gammaNaive B 3).obj (op (⟨_, b, E⟩ : EllObj B)))
    (h : (gammaOneToGammaZero B N).app _ a.1 = (gammaOneToGammaZero B N).app _ c.1) :
    ∃ g : CyclicLevelThreeGroup N, (gammaOneDiamondHom g.1).app _ a.1 = c.1 ∧
      (gammaNaiveAction B 3 g.2).asIso.hom.app _ a.2 = c.2 := by
  let X : EllObj B := ⟨_, b, E⟩
  obtain ⟨u, hu, _⟩ := existsUnique_unit_gammaOne b E hN a.1 c.1 h
  have h₃ : ((3 : ℕ) : K) ≠ 0 :=
    (Spec.natCast_residueField_ne_zero_iff default).mp
      ((naiveLevelEquiv X a.2).property.natCast_residueField_ne_zero default)
  obtain ⟨m, hm, _⟩ := EllipticCurveGeom.IsFiberwiseInjective.existsUnique_eq_comp
    (E := E) h₃ (naiveLevelEquiv X a.2).property (naiveLevelEquiv X c.2).property
  refine ⟨⟨u, .op (Matrix.GeneralLinearGroup.adjugateTranspose m)⟩, hu,
    (naiveLevelEquiv X).injective (Subtype.ext ?_)⟩
  rw [naiveLevelEquiv_gammaNaiveAction_hom_app, MulOpposite.unop_op,
    Matrix.GeneralLinearGroup.adjugateTranspose_adjugateTranspose (Fintype.card_fin 2)]
  exact hm.symm

end TauCeti.AlgebraicGeometry.ModuliProblem
