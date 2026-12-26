module

public import PeriodFibres.QuarticHomology
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.RCLike.Extend
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace PeriodFibres.Quartic.Geometry
noncomputable section
open Module

variable {F : Equation} {ι κ : Type} [Fintype ι] [Fintype κ]
variable (P : Plane F)
    (span : ∀ f : Functionals F, ∃ g h : P, ∀ x, f x = g.val x + star (h.val x))
    (direct : ∀ g h : P, (∀ x, g.val x + star (h.val x) = 0) → g = 0)
    (b : Basis ι ℤ (LinearMap.range (periods P)))

include span in
theorem period_independent : LinearIndependent ℝ (fun i => (b i).val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have zero (g : P) : ∑ i, a i • (b i).val g = 0 := by
    have h := LinearMap.congr_fun ha g
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply] at h
    exact h
  let t := (LinearMap.toSpanSingleton ℤ ℂ 1).comp (b.coord j)
  obtain ⟨g,h,e⟩ := span (t.comp (periods P).rangeRestrict)
  have eval (v : LinearMap.range (periods P)) : t v = v.val g + star (v.val h) := by
    obtain ⟨_,x,rfl⟩ := v
    exact e x
  have vanish : ∑ i, a i • t (b i) = 0 := by
    have conj (r : ℝ) (z : ℂ) : r • star z = star (r • z) := by simp
    simp_rw [eval,smul_add,conj]
    rw [Finset.sum_add_distrib,← star_sum,zero,zero,star_zero,add_zero]
  simpa [t,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply] using vanish

include direct in
theorem period_span [FiniteDimensional ℂ P] :
    Submodule.span ℝ (Set.range (periods P)) = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  by_contra hy
  obtain ⟨f,ne,kill⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
  let g := (Module.evalEquiv ℂ P).symm (f.extendRCLike (𝕜 := ℂ))
  have re (v : Dual ℂ P) : (v g).re = f v := by
    unfold g
    rw [Module.apply_evalEquiv_symm_apply]
    exact Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) f v
  have hg : g = 0 := by
    apply direct g g
    intro x
    have hx : f (periods P x) = 0 := by
      apply (Submodule.mem_bot ℝ).mp
      rw [← kill]
      exact ⟨_,Submodule.subset_span ⟨x,rfl⟩,rfl⟩
    change periods P x g + star (periods P x g) = 0
    rw [Complex.star_def,Complex.add_conj,re,hx]
    simp
  exact ne (by rw [← re,hg,map_zero,Complex.zero_re])

variable (e : Module.Dual ℂ P ≃ₗ[ℂ] (κ → ℂ))

def coordinatePeriods : middle F →ₗ[ℤ] (κ → ℂ) :=
  (e.restrictScalars ℤ).toLinearMap.comp (periods P)

omit [Fintype κ] in
include span direct b in
theorem lattice_basis [FiniteDimensional ℂ P] :
    ∃ B : Basis ι ℝ (κ → ℂ), LinearMap.range (coordinatePeriods P e) =
      Submodule.span ℤ (Set.range B) := by
  let v := fun i => (b i).val
  have hz : Submodule.span ℤ (Set.range v) = LinearMap.range (periods P) := by
    change Submodule.span ℤ (Set.range ((LinearMap.range (periods P)).subtype ∘ b)) = _
    rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]
  have top : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [← period_span P direct]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    have hx : periods P x ∈ Submodule.span ℤ (Set.range v) := by rw [hz]; exact ⟨x,rfl⟩
    have le : Submodule.span ℤ (Set.range v) ≤
        (Submodule.span ℝ (Set.range v)).restrictScalars ℤ :=
      Submodule.span_le.mpr (fun _ h => Submodule.subset_span h)
    exact le hx
  let B := Basis.mk (period_independent P span b) top
  refine ⟨B.map (e.restrictScalars ℝ),?_⟩
  unfold B
  rw [Basis.coe_map,Basis.coe_mk]
  change _ = Submodule.span ℤ (Set.range ((e.restrictScalars ℤ).toLinearMap ∘ v))
  rw [Set.range_comp,← Submodule.map_span,hz,← LinearMap.range_comp]
  rfl


theorem compact_basis_quotient (B : Basis ι ℝ (κ → ℂ)) :
    CompactSpace ((κ → ℂ) ⧸ Submodule.span ℤ (Set.range B)) := by
  let L := Submodule.span ℤ (Set.range B)
  have h := (ZSpan.fundamentalDomain_isBounded B).isCompact_closure.image L.continuous_mkQ
  have full : L.mkQ '' closure (ZSpan.fundamentalDomain B) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := L.mkQ_surjective y
    refine ⟨ZSpan.fract B x,subset_closure (ZSpan.fract_mem_fundamentalDomain B x),?_⟩
    rw [ZSpan.fract_apply,map_sub,sub_eq_self]
    exact (Submodule.Quotient.mk_eq_zero L).mpr (ZSpan.floor B x).property
  rw [full] at h
  exact ⟨h⟩

/-- Evaluation on finitely many generators embeds every plane in a finite power of ℂ. -/
theorem plane_finite [Module.Finite ℤ (middle F)] : FiniteDimensional ℂ P := by
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := ℤ) (M := middle F)
  let ev : P →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun g i => g.val (s i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective ev
  intro g h he
  exact Subtype.ext (LinearMap.ext_on_range hs (fun i => congrFun he i))

def quotientCoordinates : PeriodQuotient P ≃ₗ[ℤ]
    ((κ → ℂ) ⧸ LinearMap.range (coordinatePeriods P e)) :=
  Submodule.Quotient.equiv _ _ (e.restrictScalars ℤ) (by
    rw [← LinearMap.range_comp]
    rfl)

include span direct in
theorem period_lattice [Module.Finite ℤ (middle F)] :
    DiscreteTopology (LinearMap.range (coordinatePeriods P e)) ∧
    CompactSpace ((κ → ℂ) ⧸ LinearMap.range (coordinatePeriods P e)) := by
  let := plane_finite P
  let B := Module.Free.chooseBasis ℤ (LinearMap.range (periods P))
  obtain ⟨C,h⟩ := lattice_basis P span direct B e
  rw [h]
  exact ⟨inferInstance, compact_basis_quotient C⟩

include span direct in
theorem compact_period_model [Module.Finite ℤ (middle F)] :
    ∃ (n : ℕ) (L : Submodule ℤ (Fin n → ℂ)), DiscreteTopology L ∧
      CompactSpace ((Fin n → ℂ) ⧸ L) ∧
      Nonempty (PeriodQuotient P ≃ₗ[ℤ] ((Fin n → ℂ) ⧸ L)) := by
  let := plane_finite P
  let coords := (Module.finBasis ℂ (Dual ℂ P)).equivFun
  obtain ⟨hd,hc⟩ := period_lattice P span direct coords
  exact ⟨_,_,hd,hc,⟨quotientCoordinates P coords⟩⟩

end
end PeriodFibres.Quartic.Geometry
