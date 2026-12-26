/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Cyclic.InvariantQuotient
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.InvariantDescent
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Cyclic.LocalOrbits

/-!
# The classifying map to the coarse cyclic-level curve

The invariant projection on the family with a generator and a three-torsion basis descends
to every elliptic curve with a cyclic subgroup. Over an affine base its target is universal
for maps to arbitrary schemes.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {N : ℕ}
  (h₃ : ∀ b : B, (3 : B.residueField b) ≠ 0)
  (hN : ∀ b : B, (N : B.residueField b) ≠ 0)

include hN in
/-- The invariant projection takes the same value on two classifying maps of one cyclic subgroup. -/
private theorem comp_cyclicInvariantProjection_eq {W : EllObj B}
    (k l : W ⟶ gammaOneLevelThreeFamily B N)
    (h : (gammaZero B N).map k.op (gammaOneLevelThreeCyclic B N) =
      (gammaZero B N).map l.op (gammaOneLevelThreeCyclic B N)) :
    k.base ≫ cyclicInvariantProjection B N = l.base ≫ cyclicInvariantProjection B N :=
  comp_eq_of_changeLevel_invariant hN _
    (gammaOneLevelThreeAction_cyclicInvariantProjection B N) k l h

/-- The classifying map of an elliptic family with a cyclic subgroup to the invariant quotient. -/
noncomputable def toCyclicInvariantQuotient {X : EllObj B} (a : (gammaZero B N).obj (op X)) :
    X.base ⟶ cyclicInvariantQuotient B N :=
  descInvariant (cyclicInvariantProjection B N)
    (comp_cyclicInvariantProjection_eq hN)
    (fun _ a ↦ isFppfLocallyPullback_gammaOneLevelThreeCyclic h₃ a) X a

/-- Pulling back a family composes its classifying map with the base morphism. -/
@[reassoc]
theorem comp_toCyclicInvariantQuotient {W X : EllObj B} (p : W ⟶ X)
    (a : (gammaZero B N).obj (op X)) :
    p.base ≫ toCyclicInvariantQuotient h₃ hN a =
      toCyclicInvariantQuotient h₃ hN ((gammaZero B N).map p.op a) :=
  descInvariant_naturality _ (comp_cyclicInvariantProjection_eq hN) _ p a

/-- The universal marked family maps by the invariant-ring projection. -/
@[simp]
theorem toCyclicInvariantQuotient_universal :
    toCyclicInvariantQuotient h₃ hN (gammaOneLevelThreeCyclic B N) =
      cyclicInvariantProjection B N :=
  descInvariant_self _ (comp_cyclicInvariantProjection_eq hN) _

/-- Every scheme-valued natural invariant of elliptic curves with a cyclic subgroup factors
uniquely through the classifying map of the invariant quotient. -/
theorem existsUnique_toCyclicInvariantQuotient_desc [IsAffine B] {T : Scheme.{u}}
    (t : ∀ X : EllObj B, (gammaZero B N).obj (op X) → (X.base ⟶ T))
    (ht : ∀ {W X : EllObj B} (p : W ⟶ X) (a : (gammaZero B N).obj (op X)),
      p.base ≫ t X a = t W ((gammaZero B N).map p.op a)) :
    ∃! d : cyclicInvariantQuotient B N ⟶ T, ∀ (X : EllObj B) (a : (gammaZero B N).obj (op X)),
      toCyclicInvariantQuotient h₃ hN a ≫ d = t X a := by
  obtain ⟨d, hd, huniq⟩ := existsUnique_cyclicInvariantProjection_comp_invariant B N t
    (fun p ↦ ht p)
  refine ⟨d, ?_, ?_⟩
  · apply gammaZero_invariant_ext_of_levelThree h₃
      (t := fun _ a ↦ toCyclicInvariantQuotient h₃ hN a ≫ d) (u := t) _ (fun p ↦ ht p)
    · simpa only [toCyclicInvariantQuotient_universal] using hd
    · intro W X p a
      rw [← Category.assoc, comp_toCyclicInvariantQuotient]
  · intro d' hd'
    exact huniq d' (by
      simpa only [toCyclicInvariantQuotient_universal] using hd' _ (gammaOneLevelThreeCyclic B N))

/-- The classifying map is a morphism over the base. -/
@[reassoc (attr := simp)]
theorem toCyclicInvariantQuotient_structureMap [IsAffine B] {X : EllObj B}
    (a : (gammaZero B N).obj (op X)) :
    toCyclicInvariantQuotient h₃ hN a ≫ cyclicInvariantStructureMap B N = X.structureMap := by
  apply gammaZero_invariant_ext_of_levelThree h₃
    (fun _ a ↦ toCyclicInvariantQuotient h₃ hN a ≫ cyclicInvariantStructureMap B N)
    (fun X _ ↦ X.structureMap) _ (fun p _ ↦ p.base_structureMap) _ X a
  · intro W X p a
    rw [← Category.assoc, comp_toCyclicInvariantQuotient]
  · rw [toCyclicInvariantQuotient_universal, cyclicInvariantProjection_structureMap]

end TauCeti.AlgebraicGeometry.ModuliProblem
