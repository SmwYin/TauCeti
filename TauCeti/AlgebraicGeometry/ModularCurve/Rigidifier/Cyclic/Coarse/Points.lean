/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Cyclic.Coarse.Basic

/-!
# Geometric points of the coarse cyclic moduli scheme

Over an algebraically closed field each cyclic subgroup admits a global marking.
Two elliptic curves with cyclic subgroups determine the same geometric point exactly
when they are isomorphic over the field by an isomorphism carrying the subgroups to one another.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K] {N : ℕ}
  (h₃ : ∀ b : B, (3 : B.residueField b) ≠ 0)
  {b : Spec (.of K) ⟶ B} {E F : EllipticCurveGeom (Spec (.of K))}

include h₃

/-- A cyclic subgroup over an algebraically closed field admits a global lift
to the marked universal curve. -/
theorem exists_levelThreeMap_of_isAlgClosed
    (a : (gammaZero B N).obj (op (⟨_, b, E⟩ : EllObj B))) :
    ∃ f : (⟨_, b, E⟩ : EllObj B) ⟶ gammaOneLevelThreeFamily B N,
      (gammaZero B N).map f.op (gammaOneLevelThreeCyclic B N) = a := by
  let X : EllObj B := ⟨_, b, E⟩
  obtain ⟨𝒰, h𝒰⟩ := (isFppfLocallyPullback_iff _ a).mp
    (isFppfLocallyPullback_gammaOneLevelThreeCyclic (X := X) h₃ a)
  have : Scheme.JointlySurjective Scheme.fppfPrecoverage.{u} := by
    rw [Scheme.fppfPrecoverage]
    infer_instance
  let i := 𝒰.idx (IsLocalRing.closedPoint K)
  obtain ⟨_, hfin⟩ : Flat (𝒰.f i) ∧ LocallyOfFinitePresentation (𝒰.f i) := 𝒰.map_prop i
  obtain ⟨v, hv⟩ := ((𝒰.f i).exists_comp_eq_iff_mem_range (𝟙 (Spec (.of K)))).mpr
    (𝒰.covers (IsLocalRing.closedPoint K))
  let π := X.baseChangeFunctorHom (Over.mk (𝒰.f i))
  have hπ : v ≫ π.base = (𝟙 X : X ⟶ X).base := by
    rw [EllObj.id_base, EllObj.baseChangeFunctorHom_base]
    exact hv
  let s := EllObj.Hom.lift π (𝟙 X) v hπ
  have hs : s ≫ π = 𝟙 X := EllObj.Hom.lift_comp _ _ _ _
  obtain ⟨f, hf⟩ := h𝒰 i
  refine ⟨s ≫ f, ?_⟩
  rw [op_comp, Functor.map_comp_apply, hf, ← Functor.map_comp_apply, ← op_comp, hs]
  exact (gammaZero B N).map_id_apply (op X) a

variable [IsAffine B] (hN : ∀ b : B, (N : B.residueField b) ≠ 0)

/-- Two geometric cyclic pairs have the same classifying point exactly when there is an
isomorphism over the identity carrying one cyclic subgroup to the other. -/
theorem toCyclicInvariantQuotient_eq_iff_exists_iso
    (a : (gammaZero B N).obj (op (⟨_, b, E⟩ : EllObj B)))
    (c : (gammaZero B N).obj (op (⟨_, b, F⟩ : EllObj B))) :
    toCyclicInvariantQuotient h₃ hN a = toCyclicInvariantQuotient h₃ hN c ↔
    ∃ e : (⟨_, b, E⟩ : EllObj B) ≅ (⟨_, b, F⟩ : EllObj B),
      e.hom.base = 𝟙 _ ∧ (gammaZero B N).map e.hom.op c = a := by
  let X : EllObj B := ⟨_, b, E⟩
  let Y : EllObj B := ⟨_, b, F⟩
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_levelThreeMap_of_isAlgClosed h₃ a
    obtain ⟨g, hg⟩ := exists_levelThreeMap_of_isAlgClosed h₃ c
    have H : f.base ≫ cyclicInvariantProjection B N = g.base ≫ cyclicInvariantProjection B N := by
      rw [← toCyclicInvariantQuotient_universal h₃ hN, comp_toCyclicInvariantQuotient,
        comp_toCyclicInvariantQuotient, hf, hg]
      exact h
    obtain ⟨k, hk⟩ := (cyclicInvariantProjection_eq_iff_exists_changeLevel B N f.base g.base).mp H
    let σ := (gammaOneLevelThreeAction B N k).asIso.hom
    have hb : (𝟙 (Spec (.of K))) ≫ g.base = (f ≫ σ).base := by
      rw [Category.id_comp, EllObj.comp_base]
      exact hk.symm
    let m : X ⟶ Y := EllObj.Hom.lift g (f ≫ σ) (𝟙 _) hb
    have hm : m.base = 𝟙 _ := EllObj.Hom.lift_base _ _ _ _
    have : IsIso m := (EllObj.isIso_iff_isIso_base X m).mpr (by rw [hm]; infer_instance)
    refine ⟨asIso m, hm, ?_⟩
    change (gammaZero B N).map m.op c = a
    rw [← hg, ← Functor.map_comp_apply, ← op_comp, EllObj.Hom.lift_comp, op_comp,
      Functor.map_comp_apply, gammaZero_map_gammaOneLevelThreeAction, hf]
  · rintro ⟨e, he, ha⟩
    rw [← ha, ← comp_toCyclicInvariantQuotient, he, Category.id_comp]

/-- Every point of the invariant quotient over an algebraically closed field classifies
an elliptic curve with a cyclic subgroup over that field. -/
theorem exists_cyclicPair_toCyclicInvariantQuotient_eq
    (p : Spec (.of K) ⟶ cyclicInvariantQuotient B N) :
    ∃ (E : EllipticCurveGeom (Spec (.of K)))
      (a : (gammaZero B N).obj (op (⟨_, p ≫ cyclicInvariantStructureMap B N, E⟩ : EllObj B))),
      toCyclicInvariantQuotient h₃ hN a = p := by
  obtain ⟨q, hq⟩ := exists_lift_cyclicInvariantProjection B N p
  let V := gammaOneLevelThreeFamily B N
  have e : p ≫ cyclicInvariantStructureMap B N = q ≫ V.structureMap := by
    rw [← hq, Category.assoc, cyclicInvariantProjection_structureMap]
  rw [e]
  let k := V.baseChangeFunctorHom (Over.mk q)
  refine ⟨V.curve.baseChange q, (gammaZero B N).map k.op (gammaOneLevelThreeCyclic B N), ?_⟩
  change toCyclicInvariantQuotient h₃ hN ((gammaZero B N).map k.op _) = p
  rw [← comp_toCyclicInvariantQuotient, toCyclicInvariantQuotient_universal,
    EllObj.baseChangeFunctorHom_base]
  exact hq

end TauCeti.AlgebraicGeometry.ModuliProblem
