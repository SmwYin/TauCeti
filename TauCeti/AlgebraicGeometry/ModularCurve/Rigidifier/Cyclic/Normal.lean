/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Cyclic.InvariantQuotient
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.AlgebraicGeometry.Quotient.Normal
public import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Geometry

/-!
# Normality of the coarse cyclic moduli scheme

Over a regular affine base with invertible level the marked family is smooth, and thus its
affine parameter is regular. The finite-group invariants of its coordinate ring are normal
independently of the number of components of the marked parameter.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable (B : Scheme.{u}) (N : ℕ)

/-- With invertible level over a regular affine base, the invariant quotient of the marked
level-three curve is normal. -/
theorem isNormalScheme_cyclicInvariantQuotient [IsAffine B] [IsRegular B]
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) : IsNormalScheme (cyclicInvariantQuotient B N) := by
  let V := gammaOneLevelThreeFamily B N
  have : IsAffine V.base := isAffine_of_isAffineHom V.structureMap
  have : SmoothOfRelativeDimension 1 V.structureMap :=
    smoothOfRelativeDimension_gammaOneLevelThreeFamily_structureMap B N fun _ ↦
      (EllObj.universalLevelThree B).structureMap.natCast_residueField_ne_zero_iff.mpr (hN _)
  have : Smooth V.structureMap := SmoothOfRelativeDimension.smooth 1 V.structureMap
  have : IsRegular V.base := IsRegular.of_smooth V.structureMap
  have : IsRegularRing Γ(V.base, ⊤) :=
    IsRegular.component_regular (X := V.base) ⟨⊤, isAffineOpen_top V.base⟩
  have : IsNoetherianRing Γ(V.base, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top V.base⟩
  let := gammaOneLevelThreeSectionsAction B N
  exact TauCeti.AffineInvariantQuotient.isNormalScheme_quotient Γ(V.base, ⊤)
    (CyclicLevelThreeGroup N)

end TauCeti.AlgebraicGeometry.ModuliProblem
