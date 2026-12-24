/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel.PointMap
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.CyclicIsogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Quotient.FieldPoints
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.EllipticCurve
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Hom.Pointed

/-!
# The modular equation of a geometric cyclic quotient

Over an algebraically closed field, the projection of an elliptic curve to its quotient by a
cyclic subgroup of invertible order is an isogeny on Weierstrass models with cyclic kernel.
In characteristic zero the modular polynomial therefore vanishes on the two j-invariants.
-/

public noncomputable section

open CategoryTheory MonoidalCategory MonObj AlgebraicGeometry
open WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauCeti.AlgebraicGeometry TauCeti.ModularForm Polynomial

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

universe u

private theorem exists_projModel_with_points {K : Type u} [Field K] [DecidableEq K]
    (E : EllipticCurveGeom (Spec (.of K))) :
    ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic) (e : W.projModel ≅ E.carrier)
        (b : (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap) ≃*
          Multiplicative W.toAffine.Point),
      e.hom ≫ E.structureMap = W.projModelOver ∧ W.projModelZero ≫ e.hom = E.zero ∧
      (Scheme.ΓSpecIso (.of K)).hom E.j = W.j ∧ ∀ p : W.toAffine.Point,
        (b.symm (Multiplicative.ofAdd p)).left = (W.projModelPointsEquiv.symm p).val ≫ e.hom := by
  obtain ⟨W, _, d, hd, h0⟩ := E.exists_iso_toEllipticCurveGeom
  let e := W.toEllipticCurveGeomIso.symm ≪≫ d
  let d' : Over.mk W.toEllipticCurveGeom.structureMap ≅ Over.mk E.structureMap := Over.isoMk d hd
  let _ : IsMonHom d'.hom := isMonHom_homMk_of_mapsZero d.hom hd h0
  let b := (Hom.mulEquivCongrRight d' (𝟙_ _)).symm.trans W.toEllipticCurveGeomPointsMulEquiv
  refine ⟨W, inferInstance, e, b, ?_, ?_, ?_, ?_⟩
  · simp [e, hd, ← toEllipticCurveGeomIso_hom_projModelOver]
  · change W.projModelZero ≫ W.toEllipticCurveGeomIso.inv ≫ d.hom = E.zero
    rw [← W.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id_assoc, h0]
  · rw [← j_eq_of_iso d hd h0, j_toEllipticCurveGeom]
    exact (Scheme.ΓSpecIso (.of K)).inv_hom_id_apply W.j
  · intro p
    change (W.toEllipticCurveGeomPointsMulEquiv.symm (Multiplicative.ofAdd p) ≫ d'.hom).left = _
    rw [Over.comp_left, W.toEllipticCurveGeomPointsMulEquiv_symm_apply_left]
    exact Category.assoc _ _ _

variable {K : Type u} [Field K] [DecidableEq K]
  {E : EllipticCurveGeom (Spec (.of K))} {I : E.carrier.IdealSheafData} {N : ℕ}

namespace SubgroupQuotient

variable [IsAlgClosed K] (Q : E.SubgroupQuotient I) (h : E.IsCyclicSubgroup I N)

include h in
/-- The projection of the geometric cyclic quotient over an algebraically closed field
with `N` invertible is an algebraic isogeny on Weierstrass models, with a cyclic kernel of order
`N`. -/
theorem exists_weierstrassIsogeny (hN : (N : K) ≠ 0) :
    ∃ (W V : WeierstrassCurve K) (_ : W.IsElliptic) (_ : V.IsElliptic)
        (e : W.projModel ≅ E.carrier) (d : V.projModel ≅ Q.carrier)
        (φ : Isogeny W.toAffine V.toAffine),
      e.hom ≫ Q.π = φ.toProjModelHom.hom ≫ d.hom ∧ IsAddCyclic φ.ker ∧ Nat.card φ.ker = N ∧
        (Scheme.ΓSpecIso (.of K)).hom E.j = W.j ∧
        (Scheme.ΓSpecIso (.of K)).hom
          (Q.toEllipticCurveGeom Q.nonempty_pointedWeierstrassAtlas_of_field).j = V.j ∧
        e.hom ≫ E.structureMap = W.projModelOver ∧ W.projModelZero ≫ e.hom = E.zero ∧
        d.hom ≫ Q.structureMap = V.projModelOver ∧ V.projModelZero ≫ d.hom = Q.zero := by
  obtain ⟨P, hP, hgen⟩ := Q.exists_generator_kernel h hN
  obtain ⟨W, _, e, b, he, he0, heJ, heb⟩ := exists_projModel_with_points E
  obtain ⟨V, _, d, _, hd, hd0, hdJ, _⟩ := exists_projModel_with_points
    (Q.toEllipticCurveGeom Q.nonempty_pointedWeierstrassAtlas_of_field)
  change V.projModel ≅ Q.carrier at d
  change d.hom ≫ Q.structureMap = V.projModelOver at hd
  change V.projModelZero ≫ d.hom = Q.zero at hd0
  let f := e.hom ≫ Q.π ≫ d.inv
  let _ : f.IsOver (Spec (.of K)) := ⟨by
    change (e.hom ≫ Q.π ≫ d.inv) ≫ V.projModelOver = W.projModelOver
    simp [← hd, he]⟩
  let m : W.projModelCurve ⟶ V.projModelCurve := {hom := f}
  have h0 : W.projModelZero ≫ m.hom = V.projModelZero := by
    change W.projModelZero ≫ e.hom ≫ Q.π ≫ d.inv = _
    rw [reassoc_of% he0, reassoc_of% Q.zero_π,
      ← hd0, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let φ := Isogeny.equivProjModelHom.symm ⟨m, h0⟩
  have hm : φ.toProjModelHom = m := by
    rw [← Isogeny.coe_equivProjModelHom_apply]
    exact congrArg Subtype.val (Isogeny.equivProjModelHom.apply_symm_apply ⟨m, h0⟩)
  have hcomm : e.hom ≫ Q.π = φ.toProjModelHom.hom ≫ d.hom := by
    simp [hm, m, f]
  let v := Point.equivBaseChangeSelf W.toAffine
  let p := (b P).toAdd
  have hkill (x : W.toAffine.Point) : v x ∈ φ.ker ↔
      (b.symm (.ofAdd x)).left ≫ Q.π = Q.zero := by
    rw [Isogeny.mem_ker_iff_comp_toProjModelHom_eq_projModelZero, heb, Category.assoc, hcomm,
      ← Category.assoc, ← hd0, cancel_mono]
  have hp : v p ∈ φ.ker := by
    apply (hkill p).mpr
    change (b.symm (b P)).left ≫ Q.π = _
    rw [b.symm_apply_apply, hgen]
    exact ⟨0, Nat.pos_of_ne_zero (fun e ↦ hN (by rw [e, Nat.cast_zero])), by simp⟩
  have hk : φ.ker = AddSubgroup.zmultiples (v p) := by
    apply le_antisymm _ (AddSubgroup.zmultiples_le.mpr hp)
    intro x hx
    obtain ⟨x, rfl⟩ := v.surjective x
    obtain ⟨n, _, hn⟩ := (hgen _).mp ((hkill x).mp hx)
    have ht := congrArg (fun a ↦ (b a).toAdd) hn
    have hx' : x = (n + 1) • p := by simpa [p] using ht
    rw [hx', map_nsmul]
    exact (AddSubgroup.zmultiples (v p)).nsmul_mem (AddSubgroup.mem_zmultiples _) _
  have hcard : Nat.card φ.ker = N := by
    rw [hk, Nat.card_zmultiples, v.addOrderOf_eq]
    exact (b.orderOf_eq P).trans hP
  have hcyc : IsAddCyclic φ.ker := by rw [hk]; infer_instance
  exact ⟨W, V, inferInstance, inferInstance, e, d, φ, hcomm, hcyc, hcard, heJ, hdJ,
    he, he0, hd, hd0⟩

variable [CharZero K] [NeZero N]

omit [DecidableEq K] in
include h in
/-- The classical modular polynomial vanishes on the two j-invariants of a geometric cyclic
quotient. -/
theorem aevalAeval_modularPolynomial_quotient :
    aevalAeval ((Scheme.ΓSpecIso (.of K)).hom E.j)
      ((Scheme.ΓSpecIso (.of K)).hom
        (Q.toEllipticCurveGeom Q.nonempty_pointedWeierstrassAtlas_of_field).j)
      (modularPolynomial N) = 0 := by
  classical
  obtain ⟨W, V, _, _, _, _, φ, _, hcyc, hN, hW, hV, -⟩ :=
    Q.exists_weierstrassIsogeny h (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [hW, hV, aevalAeval_modularPolynomial_eq_zero_iff_exists_isogeny]
  exact ⟨φ, φ.card_ker_eq_degree.symm.trans hN, hcyc⟩

end SubgroupQuotient

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
