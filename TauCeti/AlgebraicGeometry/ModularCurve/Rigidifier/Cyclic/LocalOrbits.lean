/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.EqualityLocus
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Cyclic.Orbits
import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Local change of markings of a cyclic subgroup

Two classifying maps for the same embedded cyclic subgroup agree after a change of
generator and full level-three basis on an open cover, wherever N is invertible.
Consequently every invariant scheme morphism takes the same value on the two maps.
-/

public section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open TopologicalSpace

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {N : ℕ} {X : EllObj B}

private theorem exists_open_levelThreeHom_eq_iff (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (f g : X ⟶ gammaOneLevelThreeFamily B N) :
    ∃ W : X.base.Opens, ∀ {T : Scheme.{u}} (v : T ⟶ X.base),
      X.baseChangeFunctorHom (Over.mk v) ≫ f = X.baseChangeFunctorHom (Over.mk v) ≫ g ↔
        Set.range v ⊆ W := by
  let R := gammaOneLevelThreeRepresentableBy B N
  let D := gammaOneRelRepData B N
  let L := gammaNaiveRelRepData (B := B) (N := 3)
  have : Etale (D.rep X).hom := etale_gammaOneRelRepData_rep_hom X fun _ ↦
    X.structureMap.natCast_residueField_ne_zero_iff.mpr (hN _)
  have : Etale (L.rep X).hom := L.hasProperty_iff.mp hasProperty_etale_gammaNaiveRelRepData X
  obtain ⟨U, hU⟩ := exists_open_map_eq_iff X (D.representableBy X) (R.homEquiv f).1 (R.homEquiv g).1
  obtain ⟨V, hV⟩ := exists_open_map_eq_iff X (L.representableBy X) (R.homEquiv f).2 (R.homEquiv g).2
  refine ⟨U ⊓ V, fun {T} v ↦ ?_⟩
  rw [← R.homEquiv.injective.eq_iff, R.homEquiv_comp, R.homEquiv_comp, Prod.ext_iff]
  simp only [Functor.Monoidal.tensorObj_map_apply_fst, Functor.Monoidal.tensorObj_map_apply_snd]
  exact (and_congr (hU v) (hV v)).trans Set.subset_inter_iff.symm

/-- With N invertible, any two markings of the same cyclic subgroup agree
after a change of markings on a Zariski open cover. -/
theorem exists_openCover_changeLevel
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (f g : X ⟶ gammaOneLevelThreeFamily B N)
    (h : (gammaZero B N).map f.op (gammaOneLevelThreeCyclic B N) =
      (gammaZero B N).map g.op (gammaOneLevelThreeCyclic B N)) :
    ∃ W : CyclicLevelThreeGroup N → X.base.Opens, IsOpenCover W ∧
      ∀ k, X.baseChangeFunctorHom (Over.mk (W k).ι) ≫ f ≫
        (gammaOneLevelThreeAction B N k).asIso.hom =
        X.baseChangeFunctorHom (Over.mk (W k).ι) ≫ g := by
  let R := gammaOneLevelThreeRepresentableBy B N
  choose W hW using fun k : CyclicLevelThreeGroup N ↦ exists_open_levelThreeHom_eq_iff hN
    (f ≫ (gammaOneLevelThreeAction B N k).asIso.hom) g
  refine ⟨W, .mk (top_unique fun x _ ↦ ?_), fun k ↦ (hW k (W k).ι).mpr (by simp)⟩
  let K := AlgebraicClosure (X.base.residueField x)
  let v : Spec (.of K) ⟶ X.base :=
    Spec.map (CommRingCat.ofHom (algebraMap (X.base.residueField x)
      (AlgebraicClosure (X.base.residueField x)))) ≫ X.base.fromSpecResidueField x
  let b := v ≫ X.structureMap
  let E := X.curve.baseChange v
  let t := X.baseChangeFunctorHom (Over.mk v)
  have hn : (N : K) ≠ 0 :=
    (Spec.natCast_residueField_ne_zero_iff default).mp
      (b.natCast_residueField_ne_zero_iff.mpr (hN _))
  have hc : (gammaOneToGammaZero B N).app _ (R.homEquiv (t ≫ f)).1 =
      (gammaOneToGammaZero B N).app _ (R.homEquiv (t ≫ g)).1 := by
    rw [gammaOneToGammaZero_app_gammaOneLevelThreeRepresentableBy_homEquiv_fst,
      gammaOneToGammaZero_app_gammaOneLevelThreeRepresentableBy_homEquiv_fst]
    simp only [op_comp, Functor.map_comp_apply, h]
  obtain ⟨k, hk₁, hk₃⟩ := exists_changeLevel_of_same_cyclic b E hn
    (R.homEquiv (t ≫ f)) (R.homEquiv (t ≫ g)) hc
  have hk : t ≫ f ≫ (gammaOneLevelThreeAction B N k).asIso.hom = t ≫ g := by
    apply R.homEquiv.injective
    rw [← Category.assoc, homEquiv_comp_gammaOneLevelThreeAction]
    exact Prod.ext hk₁ hk₃
  apply Opens.mem_iSup.mpr
  refine ⟨k, (hW k v).mp hk ?_⟩
  exact ⟨default, X.base.fromSpecResidueField_apply x _⟩

/-- A scheme morphism invariant under changes of markings takes equal values on any two
classifying maps for the same cyclic subgroup, over arbitrary bases. -/
theorem comp_eq_of_changeLevel_invariant
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) {T : Scheme.{u}}
    (y : (gammaOneLevelThreeFamily B N).base ⟶ T)
    (hy : ∀ k : CyclicLevelThreeGroup N, (gammaOneLevelThreeAction B N k).asIso.hom.base ≫ y = y)
    (f g : X ⟶ gammaOneLevelThreeFamily B N)
    (h : (gammaZero B N).map f.op (gammaOneLevelThreeCyclic B N) =
      (gammaZero B N).map g.op (gammaOneLevelThreeCyclic B N)) : f.base ≫ y = g.base ≫ y := by
  obtain ⟨W, hW, he⟩ := exists_openCover_changeLevel hN f g h
  suffices hlocal : ∀ k : CyclicLevelThreeGroup N,
      (W k).ι ≫ f.base ≫ y = (W k).ι ≫ g.base ≫ y from
    Scheme.Cover.hom_ext (X.base.openCoverOfIsOpenCover W hW) _ _ hlocal
  intro k
  have hk : (W k).ι ≫ f.base ≫ (gammaOneLevelThreeAction B N k).asIso.hom.base =
      (W k).ι ≫ g.base := by
    have e := congrArg EllObj.Hom.base (he k)
    rw [EllObj.comp_base, EllObj.comp_base, EllObj.comp_base, EllObj.baseChangeFunctorHom_base] at e
    exact e
  have e := congrArg (· ≫ y) hk
  simp only [Category.assoc] at e
  exact (congrArg (fun z ↦ (W k).ι ≫ f.base ≫ z) (hy k)).symm.trans e

end TauCeti.AlgebraicGeometry.ModuliProblem
