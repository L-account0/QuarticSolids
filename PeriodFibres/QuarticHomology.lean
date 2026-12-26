module

public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.LinearAlgebra.Dual.Defs
public import PeriodFibres.QuarticGeometry
public import Mathlib.Topology.Instances.Complex
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits

@[expose] public section

namespace PeriodFibres.Quartic.Geometry
noncomputable section
open CategoryTheory AlgebraicTopology

variable {F G : Equation}

theorem Change.continuous_cone (c : Change F G) : Continuous c.onCone := by
  have h : Continuous (coordinates (F := F)) := continuous_induced_dom
  apply continuous_induced_rng.mpr
  exact (c.A.toLinearMap.continuous_of_finiteDimensional.comp h.fst).prodMk
    (continuous_const.mul h.snd)

theorem Change.continuous_solid (c : Change F G) : Continuous c.onSolid := by
  have h : Continuous (project (F := G)) := continuous_coinduced_rng
  exact continuous_coinduced_dom.mpr (h.comp c.continuous_cone)

def Change.homeo (c : Change F G) : Solid F ≃ₜ Solid G where
  toEquiv := c.equiv
  continuous_toFun := c.continuous_solid
  continuous_invFun := c.inverse.continuous_solid

def Change.onMiddle (c : Change F G) : middle F ≃ₗ[ℤ] middle G :=
  (middleFunctor.mapIso (TopCat.isoOfHomeo (X := TopCat.of (Solid F))
    (Y := TopCat.of (Solid G)) c.homeo)).toLinearEquiv

/-- A non-torsion integral class can be detected by a complex functional.
Extend the map on its infinite cyclic subgroup using divisibility of ℂ. -/
theorem detect (x : middle F) (hx : ¬ ∃ n : ℤ, n ≠ 0 ∧ n • x = 0) :
    ∃ f : Functionals F, f x = 1 := by
  let i := LinearMap.toSpanSingleton ℤ (middle F) x
  have hi : Function.Injective i := by
    intro a b h
    by_contra ne
    apply hx
    refine ⟨a-b, sub_ne_zero.mpr ne, ?_⟩
    have he : i (a-b) = 0 := by rw [map_sub,h,sub_self]
    have hi1 : i 1 = x := LinearMap.toSpanSingleton_apply_one _ _ _
    rw [← hi1, ← map_zsmul, zsmul_eq_mul, Int.cast_id, mul_one]
    exact he
  obtain ⟨f,hf⟩ := (Module.Baer.of_isDivisibleBy ℂ).extension_property i hi
    (LinearMap.toSpanSingleton ℤ ℂ 1)
  exact ⟨f, by simpa [i] using LinearMap.congr_fun hf 1⟩

/-- In a weight-three Hodge decomposition, F² and its conjugate span.
Only the spanning direction is needed to recover the kernel. -/
theorem period_kernel (P : Plane F)
    (span : ∀ f : Functionals F, ∃ g h : P, ∀ x, f x = g.val x + star (h.val x))
    (x : middle F) :
    periods P x = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 := by
  constructor
  · intro he
    by_contra hx
    obtain ⟨f,hf⟩ := detect x hx
    obtain ⟨g,h,e⟩ := span f
    have zero (k : P) : k.val x = 0 := LinearMap.congr_fun he k
    rw [e,zero,zero,star_zero,add_zero] at hf
    exact zero_ne_one hf
  · rintro ⟨n,hn,hx⟩
    ext f
    have eq := congrArg f.val hx
    rw [map_zsmul,map_zero,zsmul_eq_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left (Int.cast_ne_zero.mpr hn)

def Change.pull (c : Change F G) : Functionals G ≃ₗ[ℂ] Functionals F where
  toFun f := f.comp c.onMiddle.toLinearMap
  invFun f := f.comp c.onMiddle.symm.toLinearMap
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (c : Change F G) (P : Plane F) (Q : Plane G)
    (h : Q.map c.pull.toLinearMap = P)

include h in
theorem Change.range_eq :
    (LinearMap.range (periods P)).map
      (((c.pull.ofSubmodules Q P h).dualMap.restrictScalars ℤ).toLinearMap) =
      LinearMap.range (periods Q) := by
  let d := (c.pull.ofSubmodules Q P h).dualMap.restrictScalars ℤ
  have ev (x : middle F) : d (periods P x) = periods Q (c.onMiddle x) := by
    ext f
    rfl
  apply le_antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨c.onMiddle x,(ev x).symm⟩
  · rintro _ ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := c.onMiddle.surjective y
    exact ⟨_,⟨x,rfl⟩,ev x⟩

def Change.onQuotient (h : Q.map c.pull.toLinearMap = P) :
    PeriodQuotient P ≃ₗ[ℤ] PeriodQuotient Q :=
  Submodule.Quotient.equiv _ _ _ (c.range_eq P Q h)

end
end PeriodFibres.Quartic.Geometry
