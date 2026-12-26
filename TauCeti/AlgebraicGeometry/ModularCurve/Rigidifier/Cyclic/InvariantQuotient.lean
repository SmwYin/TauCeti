/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.CyclicAction
import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Geometry
public import TauCeti.AlgebraicGeometry.RationalPoint.Image
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.UniversalProperty

/-!
# The invariant quotient of the pointed level-three parameter scheme

The finite group changing the generator and the level-three basis acts on the affine
parameter. Its fixed subring defines an affine scheme, and every natural invariant
of cyclic subgroups specializes on the parameter scheme through this quotient.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AffineInvariantQuotient

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable (B : Scheme.{u}) (N : ℕ)

/-- The simultaneous action on the base of the universal family. -/
noncomputable def gammaOneLevelThreeBaseAction :
    CyclicLevelThreeGroup N →* Aut (gammaOneLevelThreeFamily B N).base :=
  ((EllObj.forget B ⋙ Over.forget B).mapAut _).comp (gammaOneLevelThreeAction B N)

/-- The group action on global functions is pullback by inverse changes of level. -/
@[instance_reducible]
noncomputable def gammaOneLevelThreeSectionsAction :
    MulSemiringAction (CyclicLevelThreeGroup N) Γ((gammaOneLevelThreeFamily B N).base, ⊤) :=
  Scheme.globalSectionsMulSemiringAction (gammaOneLevelThreeBaseAction B N)

attribute [local instance] gammaOneLevelThreeSectionsAction

/-- The affine scheme of invariant functions on the universal pointed level-three family. -/
noncomputable abbrev cyclicInvariantQuotient : Scheme.{u} :=
  quotient Γ((gammaOneLevelThreeFamily B N).base, ⊤) (CyclicLevelThreeGroup N)

/-- The projection from the universal parameter scheme to its invariant quotient. -/
@[expose] noncomputable def cyclicInvariantProjection :
    (gammaOneLevelThreeFamily B N).base ⟶ cyclicInvariantQuotient B N :=
  (gammaOneLevelThreeFamily B N).base.toSpecΓ ≫ projection _ _

private lemma action_toSpecΓ (g : CyclicLevelThreeGroup N) :
    (gammaOneLevelThreeAction B N g⁻¹).asIso.hom.base ≫
      (gammaOneLevelThreeFamily B N).base.toSpecΓ =
    (gammaOneLevelThreeFamily B N).base.toSpecΓ ≫ specComap _ _ g := by
  rw [Scheme.toSpecΓ_naturality, specComap_def]
  apply congrArg (_ ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext a
  exact (Scheme.globalSectionsMulSemiringAction_smul_def
    (gammaOneLevelThreeBaseAction B N) g a).symm

/-- The invariant projection is unchanged under a change of generator and level-three basis. -/
@[reassoc (attr := simp)]
theorem gammaOneLevelThreeAction_cyclicInvariantProjection (g : CyclicLevelThreeGroup N) :
    (gammaOneLevelThreeAction B N g).asIso.hom.base ≫ cyclicInvariantProjection B N =
      cyclicInvariantProjection B N := by
  rw [cyclicInvariantProjection, ← Category.assoc, ← inv_inv g, action_toSpecΓ,
    Category.assoc, specComap_projection]

/-- Any invariant morphism from the pointed level-three parameter to an arbitrary scheme
factors uniquely through its invariant quotient. -/
theorem existsUnique_cyclicInvariantProjection_comp [IsAffine B] {T : Scheme.{u}}
    (y : (gammaOneLevelThreeFamily B N).base ⟶ T)
    (hy : ∀ g : CyclicLevelThreeGroup N, (gammaOneLevelThreeAction B N g).asIso.hom.base ≫ y = y) :
    ∃! d : cyclicInvariantQuotient B N ⟶ T, cyclicInvariantProjection B N ≫ d = y := by
  let V := gammaOneLevelThreeFamily B N
  have : IsAffine V.base := isAffine_of_isAffineHom V.structureMap
  let e := V.base.isoSpec
  have he : e.hom = V.base.toSpecΓ := V.base.isoSpec_hom
  have h (g : CyclicLevelThreeGroup N) : specComap _ _ g ≫ e.inv ≫ y = e.inv ≫ y := by
    apply (cancel_epi e.hom).mp
    rw [← Category.assoc, he, ← action_toSpecΓ, Category.assoc, ← he, Iso.hom_inv_id_assoc, hy]
  obtain ⟨d, hd, huniq⟩ := existsUnique_desc_of_finite (e.inv ≫ y) h
  refine ⟨d, ?_, fun d' hd' ↦ huniq d' ?_⟩
  · change (V.base.toSpecΓ ≫ projection _ _) ≫ d = y
    rw [Category.assoc, hd, ← he, Iso.hom_inv_id_assoc]
  · apply (cancel_epi e.hom).mp
    rw [he, ← Category.assoc, ← cyclicInvariantProjection, hd', ← he, Iso.hom_inv_id_assoc]

/-- The value of a natural invariant on the universal cyclic subgroup descends to a unique
morphism out of the affine invariant quotient. -/
theorem existsUnique_cyclicInvariantProjection_comp_invariant [IsAffine B] {T : Scheme.{u}}
    (t : ∀ X : EllObj B, (gammaZero B N).obj (op X) → (X.base ⟶ T))
    (ht : ∀ {W X : EllObj B} (p : W ⟶ X) (a : (gammaZero B N).obj (op X)),
      p.base ≫ t X a = t W ((gammaZero B N).map p.op a)) :
    ∃! d : cyclicInvariantQuotient B N ⟶ T,
      cyclicInvariantProjection B N ≫ d = t _ (gammaOneLevelThreeCyclic B N) := by
  apply existsUnique_cyclicInvariantProjection_comp
  intro g
  rw [ht, gammaZero_map_gammaOneLevelThreeAction]

/-- The invariant parameter scheme as a scheme over the base of the moduli problem. -/
noncomputable def cyclicInvariantStructureMap [IsAffine B] : cyclicInvariantQuotient B N ⟶ B :=
  (existsUnique_cyclicInvariantProjection_comp B N (gammaOneLevelThreeFamily B N).structureMap
    (fun g ↦ (gammaOneLevelThreeAction B N g).asIso.hom.base_structureMap)).choose

@[reassoc (attr := simp)]
theorem cyclicInvariantProjection_structureMap [IsAffine B] :
    cyclicInvariantProjection B N ≫ cyclicInvariantStructureMap B N =
      (gammaOneLevelThreeFamily B N).structureMap :=
  (existsUnique_cyclicInvariantProjection_comp B N (gammaOneLevelThreeFamily B N).structureMap
    (fun g ↦ (gammaOneLevelThreeAction B N g).asIso.hom.base_structureMap)).choose_spec.1

instance [IsAffine B] : Surjective (cyclicInvariantProjection B N) := by
  have : IsAffine (gammaOneLevelThreeFamily B N).base :=
    isAffine_of_isAffineHom (gammaOneLevelThreeFamily B N).structureMap
  change Surjective ((gammaOneLevelThreeFamily B N).base.toSpecΓ ≫ projection _ _)
  infer_instance

instance [IsAffine B] : IsIntegralHom (cyclicInvariantProjection B N) := by
  have : IsAffine (gammaOneLevelThreeFamily B N).base :=
    isAffine_of_isAffineHom (gammaOneLevelThreeFamily B N).structureMap
  change IsIntegralHom ((gammaOneLevelThreeFamily B N).base.toSpecΓ ≫ projection _ _)
  infer_instance

/-- Over an affine base the invariant projection is finite, even at primes dividing the level. -/
theorem isFinite_cyclicInvariantProjection [IsAffine B] :
    IsFinite (cyclicInvariantProjection B N) := by
  have : LocallyOfFiniteType (gammaOneLevelThreeFamily B N).structureMap := by
    let U := EllObj.universalLevelThree B
    have : Smooth U.structureMap := SmoothOfRelativeDimension.smooth 1 _
    rw [gammaOneLevelThreeFamily_structureMap]
    exact inferInstanceAs
      (LocallyOfFiniteType (((gammaOneRelRepData B N).rep U).hom ≫ U.structureMap))
  have : LocallyOfFiniteType (cyclicInvariantProjection B N ≫ cyclicInvariantStructureMap B N) := by
    rw [cyclicInvariantProjection_structureMap]
    infer_instance
  exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
    ⟨inferInstance, locallyOfFiniteType_of_comp _ (cyclicInvariantStructureMap B N)⟩

/-- Every geometric point of the invariant parameter has a marked lift. -/
theorem exists_lift_cyclicInvariantProjection [IsAffine B]
    {K : Type u} [Field K] [IsAlgClosed K] (p : Spec (.of K) ⟶ cyclicInvariantQuotient B N) :
    ∃ q : Spec (.of K) ⟶ (gammaOneLevelThreeFamily B N).base,
      q ≫ cyclicInvariantProjection B N = p := by
  have := isFinite_cyclicInvariantProjection B N
  exact ((cyclicInvariantProjection B N).exists_comp_eq_iff_mem_range p).mpr (Surjective.surj _)

/-- Two marked points with values in a domain have equal image precisely when they differ by
a single simultaneous change of generator and full level-three basis. -/
theorem cyclicInvariantProjection_eq_iff_exists_changeLevel [IsAffine B] {A : Type u}
    [CommRing A] [IsDomain A] (p q : Spec (.of A) ⟶ (gammaOneLevelThreeFamily B N).base) :
    p ≫ cyclicInvariantProjection B N = q ≫ cyclicInvariantProjection B N ↔
      ∃ g : CyclicLevelThreeGroup N, p ≫ (gammaOneLevelThreeAction B N g).asIso.hom.base = q := by
  let V := gammaOneLevelThreeFamily B N
  have : IsAffine V.base := isAffine_of_isAffineHom V.structureMap
  constructor
  · intro h
    have he : (p ≫ V.base.toSpecΓ) ≫ projection _ (CyclicLevelThreeGroup N) =
        (q ≫ V.base.toSpecΓ) ≫ projection _ (CyclicLevelThreeGroup N) := by
      simpa only [Category.assoc, cyclicInvariantProjection] using h
    obtain ⟨g, hg⟩ := exists_comp_specComap_eq Γ(V.base, ⊤) (CyclicLevelThreeGroup N) he
    refine ⟨g⁻¹, (cancel_mono V.base.toSpecΓ).mp ?_⟩
    rw [Category.assoc, action_toSpecΓ, ← Category.assoc]
    exact hg
  · rintro ⟨g, rfl⟩
    rw [Category.assoc, gammaOneLevelThreeAction_cyclicInvariantProjection]

end TauCeti.AlgebraicGeometry.ModuliProblem
