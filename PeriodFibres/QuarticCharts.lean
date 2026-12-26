module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import all Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import PeriodFibres.QuarticTopology
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

namespace PeriodFibres.Quartic.Geometry
noncomputable section
open MvPolynomial

abbrev Ambient := Vec × ℂ

/-- Relate the algebraic partials used in patch_regular to the complex derivative. -/
theorem form_deriv (x : Vec) (f : Form) :
    ∃ D : Vec →L[ℂ] ℂ, HasStrictFDerivAt (fun y => eval y f) D x ∧
      ∀ i, D (Pi.single i 1) = eval x (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,?_,by simp⟩
    simp only [eval_C]
    exact hasStrictFDerivAt_const _ _
  | add p q hp hq =>
    obtain ⟨D,hD,d⟩ := hp
    obtain ⟨E,hE,e⟩ := hq
    refine ⟨D+E,?_,by simp [d,e]⟩
    simp only [map_add]
    exact hD.add hE
  | mul_X p j hp =>
    obtain ⟨D,hD,d⟩ := hp
    let L : Vec →L[ℂ] ℂ := ContinuousLinearMap.proj j
    refine ⟨eval x p • L + x j • D,?_,?_⟩
    · simp only [map_mul,eval_X]
      exact hD.mul L.hasStrictFDerivAt
    · intro i
      by_cases h : j = i
      · subst j
        simp [L,d,Derivation.leibniz]
      · simp [L,d,Derivation.leibniz,pderiv_X_of_ne h,Pi.single_eq_of_ne h]

variable {F : Equation} {i : Fin 4}

def equations (F : Equation) (i : Fin 4) (p : Ambient) : ℂ × ℂ :=
  (p.1 i - 1,p.2 * p.2 - eval p.1 F.f)

theorem equations_zero (u : Patch F i) :
    equations F i (coordinates u.val) = 0 := by
  simp [equations,coordinates,u.property,← sq,u.val.equation]

private theorem pair_onto (L M : Ambient →L[ℂ] ℂ)
    (onto : Function.Surjective L) (pivot : ∃ v, L v = 0 ∧ M v ≠ 0) :
    (L.prod M).range = ⊤ := by
  obtain ⟨v,hv,mv⟩ := pivot
  rw [LinearMap.range_eq_top]
  rintro ⟨s,t⟩
  obtain ⟨w,hw⟩ := onto s
  refine ⟨w + ((t - M w) / M v) • v,?_⟩
  apply Prod.ext
  · change L (w + ((t - M w) / M v) • v) = s
    rw [map_add,map_smul,hv,smul_zero,add_zero,hw]
  · change M (w + ((t - M w) / M v) • v) = t
    rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ mv,add_sub_cancel]

set_option maxHeartbeats 600000 in
theorem submersion (u : Patch F i) :
    ∃ D : Ambient →L[ℂ] (ℂ × ℂ),
      HasStrictFDerivAt (equations F i) D (coordinates u.val) ∧ D.range = ⊤ := by
  let p := coordinates u.val
  obtain ⟨A,hA,a⟩ := form_deriv p.1 F.f
  let X : Ambient →L[ℂ] Vec := ContinuousLinearMap.fst ℂ _ _
  let Z : Ambient →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ _ _
  let L : Ambient →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp X
  let M : Ambient →L[ℂ] ℂ := (p.2 • Z + p.2 • Z) - A.comp X
  have hM : HasStrictFDerivAt (fun q : Ambient => q.2 * q.2 - eval q.1 F.f) M p :=
    (Z.hasStrictFDerivAt.mul Z.hasStrictFDerivAt).sub
      (hA.comp p X.hasStrictFDerivAt)
  refine ⟨L.prod M,(L.hasStrictFDerivAt.sub_const 1).prodMk hM,?_⟩
  have pivot : ∃ v, L v = 0 ∧ M v ≠ 0 := by
    rcases patch_regular i u with hz | ⟨j,hj,h⟩
    · refine ⟨(0,1),by simp [L,X],?_⟩
      simpa [M,Z,X,p,coordinates,two_mul] using hz
    · refine ⟨(Pi.single j 1,0),by simp [L,X,Pi.single_eq_of_ne (Ne.symm hj)],?_⟩
      simp [M,Z,X,a]
      exact h
  exact pair_onto L M (fun s => ⟨(Pi.single i s,0),by simp [L,X]⟩) pivot

def patchCoords (u : Patch F i) := coordinates u.val

theorem patchCoords_cont : Continuous (patchCoords (F := F) (i := i)) :=
  (show Continuous (coordinates (F := F)) from continuous_induced_dom).comp continuous_subtypeVal

theorem patchCoords_inj : Function.Injective (patchCoords (F := F) (i := i)) := by
  rintro ⟨⟨x,z,_,_⟩,_⟩ ⟨⟨y,w,_,_⟩,_⟩ h
  change (x,z) = (y,w) at h
  cases h
  rfl

def ofZero (p : Ambient) (h : equations F i p = 0) : Patch F i := by
  have hx : p.1 i = 1 := sub_eq_zero.mp (congrArg Prod.fst h)
  refine ⟨⟨p.1,p.2,?_,?_⟩,hx⟩
  · intro e
    simp [e] at hx
  · rw [sq]
    exact sub_eq_zero.mp (congrArg Prod.snd h)

section
variable {K : Type} [TopologicalSpace K]
    (e : OpenPartialHomeomorph Ambient ((ℂ × ℂ) × K))
    (first : ∀ x, (e x).1 = equations F i x)

def sourcePatch (F : Equation) (i : Fin 4) : Set (Patch F i) :=
  patchCoords ⁻¹' e.source

def kernelPatch : Set K := {k | (0,k) ∈ e.target}

def localChart (first : ∀ x, (e x).1 = equations F i x) :
    sourcePatch e F i ≃ₜ kernelPatch e where
  toFun u := ⟨(e (patchCoords u.val)).2, by
    have h := e.map_source u.property
    have hz : (e (patchCoords u.val)).1 = 0 := (first _).trans (equations_zero u.val)
    change (0,(e (patchCoords u.val)).2) ∈ e.target
    rw [← hz]
    exact h⟩
  invFun k := ⟨ofZero (e.symm (0,k.val)) (by
    rw [← first,e.right_inv k.property]),e.map_target k.property⟩
  left_inv u := by
    apply Subtype.ext
    apply patchCoords_inj
    change e.symm (0,(e (patchCoords u.val)).2) = patchCoords u.val
    have hz : (e (patchCoords u.val)).1 = 0 := (first _).trans (equations_zero u.val)
    rw [← hz,Prod.mk.eta,e.left_inv u.property]
  right_inv k := by
    apply Subtype.ext
    change (e (e.symm (0,k.val))).2 = k.val
    rw [e.right_inv k.property]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (e.continuousOn.comp_continuous (patchCoords_cont.comp continuous_subtypeVal)
      (fun u => u.property)).snd
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_induced_rng.mpr
    exact e.symm.continuousOn.comp_continuous (continuous_const.prodMk continuous_subtypeVal)
      (fun k => k.property)

end

theorem patch_chart (u : Patch F i) :
    ∃ (D : Ambient →L[ℂ] (ℂ × ℂ)) (U : Set (Patch F i)) (V : Set D.ker),
      Module.finrank ℂ D.ker = 3 ∧ IsOpen U ∧ u ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  obtain ⟨D,hD,onto⟩ := submersion u
  let e := hD.implicitToOpenPartialHomeomorph _ _ onto
  refine ⟨D,sourcePatch e F i,kernelPatch e,?_,e.open_source.preimage patchCoords_cont,
    hD.mem_implicitToOpenPartialHomeomorph_source onto,?_,⟨localChart e (fun _ => rfl)⟩⟩
  · have h := D.toLinearMap.finrank_range_add_finrank_ker
    rw [onto] at h
    rw [finrank_top,Module.finrank_prod,Module.finrank_prod,Module.finrank_fintype_fun_eq_card] at h
    norm_num at h
    omega
  · exact e.open_target.preimage (continuous_const.prodMk continuous_id)

/-- Every solid point has an open neighbourhood homeomorphic to an open in ℂ³. -/
theorem solid_chart (y : Solid F) :
    ∃ (U : Set (Solid F)) (V : Set (Fin 3 → ℂ)),
      IsOpen U ∧ y ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  have hy : y ∈ ⋃ i, Set.range (patchMap (F := F) i) := by rw [patch_cover]; trivial
  obtain ⟨i,h⟩ := Set.mem_iUnion.mp hy
  obtain ⟨u,rfl⟩ := h
  obtain ⟨D,U,V,dim,ho,hu,hv,⟨c⟩⟩ := patch_chart u
  let e := (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (show Module.finrank ℂ D.ker = Module.finrank ℂ (Fin 3 → ℂ) by
      rw [dim,Module.finrank_fintype_fun_eq_card,Fintype.card_fin])).some
  let t := e.toContinuousLinearEquiv.toHomeomorph
  let f := (patch_open F i).toIsEmbedding.homeomorphImage U
  exact ⟨_,_,(patch_open F i).isOpenMap U ho,⟨u,hu,rfl⟩,t.isOpenMap V hv,
    ⟨f.symm.trans (c.trans (t.image V))⟩⟩

theorem form_analytic (x : Vec) (f : Form) :
    AnalyticAt ℂ (fun y => eval y f) x := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul,eval_X]
    exact hp.mul ((ContinuousLinearMap.proj j : Vec →L[ℂ] ℂ).analyticAt x)

theorem equations_analytic (F : Equation) (i : Fin 4) (p : Ambient) :
    AnalyticAt ℂ (equations F i) p := by
  let X : Ambient →L[ℂ] Vec := ContinuousLinearMap.fst ℂ _ _
  let Z : Ambient →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ _ _
  let L : Ambient →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp X
  have hz := Z.analyticAt p
  exact ((L.analyticAt p).sub analyticAt_const).prod
    ((hz.mul hz).sub ((form_analytic p.1 F.f).comp (X.analyticAt p)))

private theorem analytic_inverse {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [CompleteSpace K] (φ : ImplicitFunctionData ℂ Ambient (ℂ × ℂ) K)
    (h : AnalyticAt ℂ φ.prodFun φ.pt) :
    AnalyticAt ℂ φ.toOpenPartialHomeomorph.symm (φ.prodFun φ.pt) := by
  let I := φ.leftDeriv.equivProdOfSurjectiveOfIsCompl φ.rightDeriv
    φ.range_leftDeriv φ.range_rightDeriv φ.isCompl_ker
  obtain ⟨p,hp⟩ := h
  have h1 := hp.hasFDerivAt.unique φ.hasStrictFDerivAt.hasFDerivAt
  have he : p 1 = (continuousMultilinearCurryFin1 ℂ Ambient ((ℂ × ℂ) × K)).symm I :=
    (continuousMultilinearCurryFin1 ℂ Ambient ((ℂ × ℂ) × K)).eq_symm_apply.mpr h1
  exact (φ.toOpenPartialHomeomorph.hasFPowerSeriesAt_symm
    φ.pt_mem_toOpenPartialHomeomorph_source hp he).analyticAt

theorem chart_analytic (p : Ambient) (D : Ambient →L[ℂ] (ℂ × ℂ))
    (hd : HasStrictFDerivAt (equations F i) D p) (onto : D.range = ⊤) :
    let e := hd.implicitToOpenPartialHomeomorph _ _ onto
    AnalyticAt ℂ e p ∧ AnalyticAt ℂ e.symm (e p) := by
  let hker := D.ker_closedComplemented_of_finiteDimensional_range
  let φ := hd.implicitFunctionDataOfComplemented _ _ onto hker
  have h : AnalyticAt ℂ φ.prodFun φ.pt := by
    have right := (Classical.choose hker).analyticAt (p-p)
    exact (equations_analytic F i p).prod
      (right.comp (f := fun x => x - p) ((analyticAt_id (𝕜 := ℂ) (z := p)).sub analyticAt_const))
  exact ⟨h,analytic_inverse φ h⟩

/-- The inverse chart in ambient coordinates is analytic at the origin. -/
theorem parametrization_analytic (u : Patch F i) (D : Ambient →L[ℂ] (ℂ × ℂ))
    (hd : HasStrictFDerivAt (equations F i) D (patchCoords u)) (onto : D.range = ⊤) :
    let e := hd.implicitToOpenPartialHomeomorph _ _ onto
    AnalyticAt ℂ (fun k : D.ker => e.symm (0,k)) 0 := by
  have h := (chart_analytic _ D hd onto).2
  rw [hd.implicitToOpenPartialHomeomorph_self onto,
    show equations F i (patchCoords u) = 0 from equations_zero u] at h
  exact h.comp (f := fun k : D.ker => ((0 : ℂ × ℂ),k)) (analyticAt_const.prod analyticAt_id)

end
end PeriodFibres.Quartic.Geometry
