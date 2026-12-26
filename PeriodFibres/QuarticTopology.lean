module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import PeriodFibres.QuarticHomology
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

namespace PeriodFibres.Quartic.Geometry
noncomputable section
open Topology MvPolynomial

variable {F : Equation}

def rescale (c : ℂ) (hc : c ≠ 0) (u : Cone F) : Cone F where
  x := c • u.x
  z := c ^ 2 * u.z
  nonzero := smul_ne_zero hc u.nonzero
  equation := by rw [quartic_scale, mul_pow, ← pow_mul, u.equation]

theorem continuous_rescale (c : ℂ) (hc : c ≠ 0) :
    Continuous (rescale (F := F) c hc) := by
  have h : Continuous (coordinates (F := F)) := continuous_induced_dom
  apply continuous_induced_rng.mpr
  exact ((continuous_const (y := c)).smul h.fst).prodMk ((continuous_const (y := c^2)).mul h.snd)

theorem rescale_project (c : ℂ) (hc : c ≠ 0) (u : Cone F) :
    project u = project (rescale c hc u) :=
  Quotient.sound ⟨c,hc,rfl,rfl⟩

theorem openProject (F : Equation) : IsOpenQuotientMap (project (F := F)) := by
  refine ⟨?_,continuous_coinduced_rng,?_⟩
  · exact fun y => Quotient.exists_rep y
  intro S hS
  apply isOpen_coinduced.mpr
  have sat : project ⁻¹' (project '' S) =
      ⋃ c : ℂ, ⋃ hc : c ≠ 0, rescale c hc ⁻¹' S := by
    ext u
    constructor
    · rintro ⟨v,hv,e⟩
      obtain ⟨c,hc,hx,hz⟩ := Quotient.exact e.symm
      have eq : rescale c hc u = v := by
        cases v
        simp_all only [rescale]
      exact Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr ⟨hc,show rescale c hc u ∈ S by rwa [eq]⟩⟩
    · intro h
      obtain ⟨c,h⟩ := Set.mem_iUnion.mp h
      obtain ⟨hc,hu⟩ := Set.mem_iUnion.mp h
      exact ⟨_,hu,(rescale_project c hc u).symm⟩
  rw [sat]
  exact isOpen_iUnion fun c => isOpen_iUnion fun hc => hS.preimage (continuous_rescale c hc)

/-- Equations cutting out the scaling relation without choosing a chart. -/
theorem same_point (u v : Cone F) : project u = project v ↔
    (∀ i j, v.x i * u.x j = v.x j * u.x i) ∧
    (∀ i, v.z * (u.x i)^2 = u.z * (v.x i)^2) := by
  constructor
  · intro e
    obtain ⟨c,_,hx,hz⟩ := Quotient.exact e
    rw [hx,hz]
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow]
    constructor
    · intro i j; ac_rfl
    · intro i; ac_rfl
  rintro ⟨h,k⟩
  obtain ⟨i,hi⟩ : ∃ i, u.x i ≠ 0 := by
    by_contra! hn
    exact u.nonzero (funext hn)
  let c := v.x i / u.x i
  have hx : v.x = c • u.x := by
    funext j
    change v.x j = v.x i / u.x i * u.x j
    rw [div_mul_eq_mul_div, eq_div_iff hi]
    exact h j i
  have hc : c ≠ 0 := by
    intro e
    exact v.nonzero (by rw [hx,e,zero_smul])
  apply Quotient.sound
  refine ⟨c,hc,hx,?_⟩
  unfold c
  rw [div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ hi)]
  exact (k i).trans (mul_comm _ _)

instance solidHausdorff (F : Equation) : T2Space (Solid F) := by
  apply (t2Space_iff_of_isOpenQuotientMap (openProject F)).mpr
  have h : Continuous (coordinates (F := F)) := continuous_induced_dom
  have hx (i : Fin 4) : Continuous (fun u : Cone F => u.x i) :=
    (continuous_apply i).comp h.fst
  have hz : Continuous (fun u : Cone F => u.z) := h.snd
  simp_rw [same_point,Set.ofPred_and,Set.ofPred_forall]
  apply IsClosed.inter
  · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    exact isClosed_eq (((hx i).comp continuous_snd).mul ((hx j).comp continuous_fst))
      (((hx j).comp continuous_snd).mul ((hx i).comp continuous_fst))
  · refine isClosed_iInter fun i => ?_
    exact isClosed_eq ((hz.comp continuous_snd).mul (((hx i).comp continuous_fst).pow 2))
      ((hz.comp continuous_fst).mul (((hx i).comp continuous_snd).pow 2))

def slice (F : Equation) : Set (Vec × ℂ) :=
  {p | ‖p.1‖ = 1 ∧ p.2 ^ 2 = eval p.1 F.f}

theorem compactSlice (F : Equation) : IsCompact (slice F) := by
  have hs := isCompact_sphere (0 : Vec) 1
  have he := MvPolynomial.continuous_eval F.f
  obtain ⟨R,hR⟩ := (hs.image he).isBounded.exists_norm_le
  have closed : IsClosed (slice F) :=
    (isClosed_eq continuous_fst.norm continuous_const).inter
      (isClosed_eq (continuous_snd.pow 2) (he.comp continuous_fst))
  refine (hs.prod (isCompact_closedBall (0 : ℂ) (R+1))).of_isClosed_subset closed ?_
  rintro ⟨x,z⟩ ⟨hx,hz⟩
  have h : x ∈ Metric.sphere (0 : Vec) 1 := by simpa [Metric.mem_sphere] using hx
  refine ⟨h,?_⟩
  have bound := hR _ ⟨x,h,rfl⟩
  change ‖eval x F.f‖ ≤ R at bound
  change z ^ 2 = eval x F.f at hz
  rw [← hz,norm_pow] at bound
  change z ∈ Metric.closedBall (0 : ℂ) (R+1)
  rw [Metric.mem_closedBall,dist_zero_right]
  nlinarith [sq_nonneg (‖z‖ - 1)]

def fromSlice (p : slice F) : Cone F where
  x := p.val.1
  z := p.val.2
  nonzero := fun h => by
    have e := p.property.1
    rw [h,norm_zero] at e
    exact zero_ne_one e
  equation := p.property.2

instance solidCompact (F : Equation) : CompactSpace (Solid F) := by
  let := isCompact_iff_compactSpace.mp (compactSlice F)
  have cont : Continuous (fromSlice (F := F)) :=
    continuous_induced_rng.mpr continuous_subtypeVal
  refine Function.Surjective.compactSpace ((openProject F).continuous.comp cont) ?_
  intro y
  obtain ⟨u,rfl⟩ := (openProject F).surjective y
  let c : ℂ := (‖u.x‖ : ℂ)⁻¹
  have hn := norm_ne_zero_iff.mpr u.nonzero
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hn)
  let v := rescale c hc u
  have hv : ‖v.x‖ = 1 := by
    change ‖c • u.x‖ = 1
    rw [norm_smul]
    simp [c,hn]
  exact ⟨⟨coordinates v,hv,v.equation⟩,(rescale_project c hc u).symm⟩

/-- Affine patch of the weighted hypersurface with xᵢ fixed to one. -/
abbrev Patch (F : Equation) (i : Fin 4) := {u : Cone F // u.x i = 1}
abbrev Domain (F : Equation) (i : Fin 4) := {u : Cone F // u.x i ≠ 0}

def normalize (i : Fin 4) (u : Domain F i) : Patch F i :=
  ⟨rescale _ (inv_ne_zero u.property) u.val, by
    change (u.val.x i)⁻¹ * u.val.x i = 1
    exact inv_mul_cancel₀ u.property⟩

theorem normalize_continuous (i : Fin 4) : Continuous (normalize (F := F) i) := by
  have h : Continuous (coordinates (F := F)) := continuous_induced_dom
  have w := h.comp (continuous_subtypeVal (p := fun u : Cone F => u.x i ≠ 0))
  have inv : Continuous (fun u : Domain F i => (u.val.x i)⁻¹) :=
    ((continuous_apply i).comp w.fst).inv₀ fun u => u.property
  apply Continuous.subtype_mk
  apply continuous_induced_rng.mpr
  exact (inv.smul w.fst).prodMk ((inv.pow 2).mul w.snd)

def patchMap (i : Fin 4) (u : Patch F i) : Solid F := project u.val

theorem patch_injective (i : Fin 4) : Function.Injective (patchMap (F := F) i) := by
  rintro ⟨⟨x,z,hx,hz⟩,px⟩ ⟨⟨y,w,hy,hw⟩,py⟩ e
  obtain ⟨c,_,eq,ez⟩ := Quotient.exact e
  change y = c • x at eq
  change w = c ^ 2 * z at ez
  change x i = 1 at px
  change y i = 1 at py
  have hc : c = 1 := by simpa [eq,px] using py
  simp only [hc,one_smul,one_pow,one_mul] at eq ez
  subst y
  subst w
  rfl

theorem patch_open (F : Equation) (i : Fin 4) :
    IsOpenEmbedding (patchMap (F := F) i) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((openProject F).continuous.comp continuous_subtypeVal) (patch_injective i) ?_
  intro S hS
  have h : Continuous (coordinates (F := F)) := continuous_induced_dom
  have ho : IsOpen {u : Cone F | u.x i ≠ 0} :=
    isOpen_ne_fun ((continuous_apply i).comp h.fst) continuous_const
  have eq : patchMap i '' S =
      project '' (Subtype.val '' (normalize i ⁻¹' S)) := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      have hn : u.val.x i ≠ 0 := by rw [u.property]; exact one_ne_zero
      let v : Domain F i := ⟨u.val,hn⟩
      have ev : normalize i v = u :=
        patch_injective i (rescale_project _ (inv_ne_zero hn) u.val).symm
      exact ⟨_,⟨v,show normalize i v ∈ S by rwa [ev],rfl⟩,rfl⟩
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨normalize i v,hv,(rescale_project _ (inv_ne_zero v.property) v.val).symm⟩
  rw [eq]
  exact (openProject F).isOpenMap _ (ho.isOpenEmbedding_subtypeVal.isOpenMap _
    (hS.preimage (normalize_continuous i)))

theorem patch_cover (F : Equation) :
    (⋃ i, Set.range (patchMap (F := F) i)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨u,rfl⟩ := (openProject F).surjective y
  obtain ⟨i,hi⟩ : ∃ i, u.x i ≠ 0 := by
    by_contra! hn
    exact u.nonzero (funext hn)
  exact Set.mem_iUnion.mpr ⟨i,normalize i ⟨u,hi⟩,(rescale_project _ (inv_ne_zero hi) u).symm⟩

/-- The derivative in the coordinate fixed to one cannot be the only
nonzero partial of the equation at a point on the branch surface. -/
theorem patch_regular (i : Fin 4) (u : Patch F i) :
    2 * u.val.z ≠ 0 ∨ ∃ j, j ≠ i ∧ eval u.val.x (pderiv j F.f) ≠ 0 := by
  by_cases hz : u.val.z = 0
  · right
    have hf : eval u.val.x F.f = 0 := by rw [← u.val.equation,hz]; simp
    by_contra! h
    have e := congrArg (eval u.val.x) F.degree.sum_X_mul_pderiv
    rw [map_sum,map_nsmul,hf,smul_zero,Finset.sum_eq_single i] at e
    · rw [map_mul,eval_X,u.property,one_mul] at e
      obtain ⟨j,hj⟩ := F.regular u.val.x u.val.nonzero hf
      rcases eq_or_ne j i with rfl | ne
      · exact hj e
      · exact hj (h j ne)
    · intro j _ ne
      rw [map_mul,h j ne,mul_zero]
    · simp
  exact Or.inl (mul_ne_zero (by norm_num) hz)

end
end PeriodFibres.Quartic.Geometry
