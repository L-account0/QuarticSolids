module

public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.Algebra.Category.ModuleCat.Products
public import PeriodFibres.QuarticLattice
public import PeriodFibres.QuarticAtlas
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

namespace PeriodFibres.Quartic.Homology
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology

def H (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)

variable {X : Type} [TopologicalSpace X]

abbrev groupAt (n : ℕ) (X : Type) [TopologicalSpace X] := (H n).obj (TopCat.of X)

theorem point_finite (n : ℕ) : Module.Finite ℤ (groupAt n Unit) := by
  by_cases hn : n = 0
  · subst n
    let e : groupAt 0 Unit ≅ ModuleCat.of ℤ ℤ :=
      singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat ℤ)
        (ModuleCat.of ℤ ℤ) (TopCat.of Unit) ≪≫ coproductUniqueIso _
    exact Module.Finite.of_surjective e.symm.toLinearEquiv.toLinearMap e.symm.toLinearEquiv.surjective
  · have hz : IsZero (groupAt n Unit) :=
      isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat ℤ)
        n (ModuleCat.of ℤ ℤ) (TopCat.of Unit) hn
    let := ModuleCat.isZero_iff_subsingleton.mp hz
    exact ⟨by rw [Subsingleton.elim (⊤ : Submodule ℤ (groupAt n Unit)) ⊥]; exact Submodule.fg_bot⟩

theorem contractible_finite (n : ℕ) (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    Module.Finite ℤ (groupAt n X) := by
  obtain ⟨x,⟨h⟩⟩ := id_nullhomotopic X
  let a := TopCat.ofHom (ContinuousMap.const X ())
  let b := TopCat.ofHom (ContinuousMap.const Unit x)
  have hom : TopCat.Homotopy (𝟙 (TopCat.of X)) (a ≫ b) := h
  have eq : (H n).map (𝟙 (TopCat.of X)) = (H n).map (a ≫ b) :=
    hom.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) n
  rw [(H n).map_id,(H n).map_comp] at eq
  let := point_finite n
  apply Module.Finite.of_surjective ((H n).map b).hom
  intro y
  exact ⟨(H n).map a y, DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq.symm) y⟩

/-- Finite image through the middle of two successive inclusions.
The boundary detects classes modulo the two piece images. -/
theorem finite_through {R : Type} [CommRing R] [IsNoetherianRing R] {A B C D : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] [Module R A] [Module R B] [Module R C] [Module R D]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (d : B →ₗ[R] D)
    (small : (d.comp f).range.FG) (pieces : ((LinearMap.ker d).map g).FG) :
    (g.comp f).range.FG := by
  let p := LinearMap.fst R C D
  let q := LinearMap.snd R C D
  let S := ((g.prod d).comp f).range
  have hs : S.FG := by
    apply Submodule.fg_of_fg_map_of_fg_inf_ker q
    · rw [← LinearMap.range_comp]
      exact small
    · refine (pieces.map (LinearMap.inl R C D)).of_le ?_
      rintro _ ⟨⟨x,rfl⟩,hx⟩
      change d (f x) = 0 at hx
      refine ⟨g (f x),⟨f x,hx,rfl⟩,?_⟩
      exact Prod.ext rfl hx.symm
  have h := hs.map p
  rw [← LinearMap.range_comp] at h
  exact h

theorem empty_finite (n : ℕ) (X : Type) [TopologicalSpace X] [IsEmpty X] :
    Module.Finite ℤ (groupAt n X) := by
  have hz : IsZero (groupAt n X) := by
    by_cases hn : n = 0
    · subst n
      let e := singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat ℤ)
        (ModuleCat.of ℤ ℤ) (TopCat.of X)
      apply IsZero.of_iso _ e
      rw [IsZero.iff_id_eq_zero]
      apply Sigma.hom_ext
      intro i
      exact isEmptyElim (show X from i)
    exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat ℤ)
      n (ModuleCat.of ℤ ℤ) (TopCat.of X) hn
  let := ModuleCat.isZero_iff_subsingleton.mp hz
  exact ⟨by rw [Subsingleton.elim (⊤ : Submodule ℤ (groupAt n X)) ⊥]; exact Submodule.fg_bot⟩

variable {S T U V : Set X}

def inc (n : ℕ) (h : S ⊆ T) : groupAt n S →ₗ[ℤ] groupAt n T :=
  ((H n).map (TopCat.ofHom (ContinuousMap.inclusion h))).hom

theorem inc_comp (n : ℕ) (a : S ⊆ T) (b : T ⊆ U) :
    (inc n b).comp (inc n a) = inc n (a.trans b) := by
  have h := (H n).map_comp (TopCat.ofHom (ContinuousMap.inclusion a))
    (TopCat.ofHom (ContinuousMap.inclusion b))
  exact congrArg ModuleCat.Hom.hom h.symm

def smallImage (n : ℕ) (a : S ⊆ U) := (inc n a).range.FG

theorem smaller (n : ℕ) (a : S ⊆ T) (b : T ⊆ U) (h : smallImage n b) :
    smallImage n (a.trans b) := by
  unfold smallImage
  rw [← inc_comp n a b]
  exact Submodule.FG.of_le h (LinearMap.range_comp_le_range _ _)

/-- A neighbourhood of the compact set whose inclusion has finite image. -/
def captures (n : ℕ) (U K : Set X) : Prop :=
  ∃ V : Set X, ∃ a : V ⊆ U, IsOpen V ∧ closure K ⊆ V ∧ smallImage n a

/-- The required part of the integral Mayer–Vietoris sequence for open pairs.
Only used in positive degrees. -/
structure Boundary (X : Type) [TopologicalSpace X] (n : ℕ) where
  δ : ∀ (S T : Set X), IsOpen S → IsOpen T →
    groupAt n (S ∪ T : Set X) →ₗ[ℤ] groupAt (n-1) (S ∩ T : Set X)
  exactAt : ∀ S T hs ht, (δ S T hs ht).ker ≤
    (inc n (Set.subset_union_left (s := S) (t := T))).range ⊔
    (inc n (Set.subset_union_right (s := S) (t := T))).range
  natural : ∀ S T U V hs ht hu hv (a : S ⊆ U) (b : T ⊆ V),
    (δ U V hu hv).comp (inc n (Set.union_subset_union a b)) =
    (inc (n-1) (Set.inter_subset_inter a b)).comp (δ S T hs ht)

theorem join {n : ℕ} (B : Boundary X n) (hs : IsOpen S) (ht : IsOpen T)
    (hu : IsOpen U) (hv : IsOpen V) (a : S ⊆ U) (b : T ⊆ V)
    {W : Set X} (u : U ⊆ W) (v : V ⊆ W) (fu : smallImage n u) (fv : smallImage n v)
    (low : smallImage (n-1) (Set.inter_subset_inter a b)) :
    smallImage n (Set.union_subset (a.trans u) (b.trans v)) := by
  let w := Set.union_subset u v
  let j := Set.union_subset_union a b
  unfold smallImage
  rw [← inc_comp n j w]
  apply finite_through (inc n j) (inc n w) (B.δ U V hu hv)
  · rw [B.natural S T U V hs ht hu hv a b]
    exact Submodule.FG.of_le low (LinearMap.range_comp_le_range _ _)
  · apply Submodule.FG.of_le _ (Submodule.map_mono (B.exactAt U V hu hv))
    rw [Submodule.map_sup,← LinearMap.range_comp,← LinearMap.range_comp,
      inc_comp,inc_comp]
    exact Submodule.FG.sup fu fv

def LocalContractions (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (W : Set X), IsOpen W → ∀ x ∈ W, ∃ V : Set X,
    IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ ContractibleSpace V

open Geometry in
theorem solid_contractions (F : Equation) : LocalContractions (Solid F) := by
  intro W hw x hx
  let a := chartAt ModelSpace x
  have ha : x ∈ a.source := mem_chart_source _ _
  have ht := a.map_source ha
  have hW : a.symm (a x) ∈ W := by rwa [a.left_inv ha]
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (a.open_target.mem_nhds ht)
      ((a.symm.continuousAt ht).preimage_mem_nhds (hw.mem_nhds hW)))
  let D := Metric.ball (a x) r
  have incl : D ⊆ a.symm.source := fun _ h => (sub h).1
  have ho : IsOpen (a.symm '' D) := a.symm.isOpen_image_of_subset_source Metric.isOpen_ball incl
  have hm : a x ∈ D := Metric.mem_ball_self hr
  refine ⟨_,ho,⟨a x,hm,a.left_inv ha⟩,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (sub hy).2
  · let := (convex_ball (a x) r).contractibleSpace ⟨_,hm⟩
    exact (a.symm.homeomorphOfImageSubsetSource incl rfl).symm.contractibleSpace

variable [CompactSpace X] [T2Space X]

theorem capture_step {n : ℕ} (B : Boundary X n) (loc : LocalContractions X)
    (low : ∀ S U : Set X, IsOpen U → ∀ a : S ⊆ U, closure S ⊆ U →
      smallImage (n-1) a) (W : Set X) (hw : IsOpen W) (K : Set X)
    (hk : IsCompact K) (kw : K ⊆ W) : captures n W K := by
  apply hk.induction_on (p := captures n W)
  · let := empty_finite n (↥(∅ : Set X))
    exact ⟨∅,Set.empty_subset _,isOpen_empty,by simp,Submodule.fg_range _⟩
  · rintro s t h ⟨V,a,ho,hv,hf⟩
    exact ⟨V,a,ho,(closure_mono h).trans hv,hf⟩
  · rintro s t ⟨A,a,ha,sa,fa⟩ ⟨C,c,hc,tc,fc⟩
    obtain ⟨P,hp,sp,pa⟩ := isClosed_closure.isCompact.exists_isOpen_closure_subset
      (ha.mem_nhdsSet.mpr sa)
    obtain ⟨Q,hq,tq,qc⟩ := isClosed_closure.isCompact.exists_isOpen_closure_subset
      (hc.mem_nhdsSet.mpr tc)
    have i := Set.Subset.trans subset_closure pa
    have j := Set.Subset.trans subset_closure qc
    refine ⟨P ∪ Q,_,hp.union hq,?_,join B hp hq ha hc i j a c fa fc ?_⟩
    · rw [closure_union]
      exact Set.union_subset_union sp tq
    · apply low _ _ (ha.inter hc)
      exact Set.subset_inter ((closure_mono Set.inter_subset_left).trans pa)
        ((closure_mono Set.inter_subset_right).trans qc)
  · intro x hx
    obtain ⟨V,ho,hv,a,con⟩ := loc W hw x (kw hx)
    obtain ⟨S,hs,hxS,hSV⟩ := isCompact_singleton.exists_isOpen_closure_subset
      (ho.mem_nhdsSet.mpr (Set.singleton_subset_iff.mpr hv))
    let := contractible_finite n V
    exact ⟨S,mem_nhdsWithin_of_mem_nhds (hs.mem_nhds (hxS rfl)),
      V,a,ho,hSV,Submodule.fg_range _⟩

private def componentInc (h : S ⊆ T) : ZerothHomotopy S → ZerothHomotopy T :=
  ZerothHomotopy.lift (fun x => .mk (Set.inclusion h x))
    (fun _ _ p => ZerothHomotopy.sound (p.map (continuous_inclusion h)))

omit [CompactSpace X] [T2Space X] in
private theorem components_union (A B : Set X)
    [Finite (ZerothHomotopy A)] [Finite (ZerothHomotopy B)] :
    Finite (ZerothHomotopy (↥(A ∪ B : Set X))) := by
  let f : ZerothHomotopy A ⊕ ZerothHomotopy B → ZerothHomotopy (↥(A ∪ B : Set X)) :=
    Sum.elim (componentInc Set.subset_union_left) (componentInc Set.subset_union_right)
  apply Finite.of_surjective f
  intro y
  obtain ⟨⟨x,hx⟩,rfl⟩ := ZerothHomotopy.mk_surjective y
  rcases hx with h | h
  · exact ⟨Sum.inl (.mk ⟨x,h⟩),rfl⟩
  · exact ⟨Sum.inr (.mk ⟨x,h⟩),rfl⟩

theorem zero_finite (Y : Type) [TopologicalSpace Y] [Finite (ZerothHomotopy Y)] :
    Module.Finite ℤ (groupAt 0 Y) := by
  classical
  let := Fintype.ofFinite (ZerothHomotopy Y)
  let e := (TopCat.singularHomology₀Iso (TopCat.of Y) (ModuleCat.of ℤ ℤ) ≪≫
    ModuleCat.coprodIsoDirectSum _).toLinearEquiv
  let t := DirectSum.linearEquivFunOnFintype ℤ (ZerothHomotopy Y) (fun _ => ℤ)
  exact Module.Finite.of_surjective (e.trans t).symm.toLinearMap (e.trans t).symm.surjective

omit [T2Space X] in
theorem zero_image (loc : LocalContractions X) (hu : IsOpen U)
    (a : S ⊆ U) (h : closure S ⊆ U) : smallImage 0 a := by
  have cover : ∃ V : Set X, closure S ⊆ V ∧ V ⊆ U ∧ Finite (ZerothHomotopy V) := by
    apply isClosed_closure.isCompact.induction_on
      (p := fun K => ∃ V : Set X, K ⊆ V ∧ V ⊆ U ∧ Finite (ZerothHomotopy V))
    · exact ⟨∅,Set.Subset.refl _,Set.empty_subset _,Finite.of_surjective _
        (ZerothHomotopy.mk_surjective (X := ↥(∅ : Set X)))⟩
    · rintro s t st ⟨V,tv,vu,hv⟩
      exact ⟨V,st.trans tv,vu,hv⟩
    · rintro s t ⟨A,sa,au,ha⟩ ⟨B,tb,bu,hb⟩
      exact ⟨A ∪ B,Set.union_subset_union sa tb,Set.union_subset au bu,components_union A B⟩
    · intro x hx
      obtain ⟨V,ho,hv,vu,con⟩ := loc U hu x (h hx)
      exact ⟨V,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hv),V,Set.Subset.refl _,vu,inferInstance⟩
  obtain ⟨V,sv,vu,hv⟩ := cover
  let := zero_finite V
  exact smaller 0 (Set.Subset.trans subset_closure sv) vu (Submodule.fg_range _)

theorem relatively_compact (n : ℕ) (B : ∀ k, 0 < k → k ≤ n → Boundary X k)
    (loc : LocalContractions X) (S U : Set X) (hu : IsOpen U)
    (a : S ⊆ U) (h : closure S ⊆ U) : smallImage n a := by
  induction n generalizing S U with
  | zero => exact zero_image loc hu a h
  | succ n ih =>
    obtain ⟨V,b,_,hv,hb⟩ := capture_step (B (n+1) (by omega) le_rfl) loc
      (ih (fun k pos hk => B k pos (by omega))) U hu (closure S) isClosed_closure.isCompact h
    rw [closure_closure] at hv
    exact smaller _ (Set.Subset.trans subset_closure hv) b hb

theorem global_finite (n : ℕ) (B : ∀ k, 0 < k → k ≤ n → Boundary X k) (loc : LocalContractions X) :
    Module.Finite ℤ (groupAt n X) := by
  have hf := relatively_compact n B loc Set.univ Set.univ isOpen_univ
    (Set.Subset.refl _) (Set.subset_univ _)
  have e : inc n (Set.Subset.refl (Set.univ : Set X)) = LinearMap.id :=
    congrArg ModuleCat.Hom.hom ((H n).map_id (TopCat.of (↥(Set.univ : Set X))))
  unfold smallImage at hf
  rw [e,LinearMap.range_id] at hf
  let : Module.Finite ℤ (groupAt n (↥(Set.univ : Set X))) := ⟨hf⟩
  let iso := (H n).mapIso (TopCat.isoOfHomeo (X := TopCat.of (↥(Set.univ : Set X)))
    (Y := TopCat.of X) (Homeomorph.Set.univ X))
  exact Module.Finite.of_surjective iso.toLinearEquiv.toLinearMap iso.toLinearEquiv.surjective

open Geometry in
theorem solid_zero_finite (F : Equation) : Module.Finite ℤ (groupAt 0 (Solid F)) :=
  global_finite 0 (fun _ hp h => False.elim (by omega)) (solid_contractions F)

open Geometry in
theorem middle_finite (F : Equation) (B : ∀ k, 0 < k → k ≤ 3 → Boundary (Solid F) k) :
    Module.Finite ℤ (middle F) :=
  global_finite 3 B (solid_contractions F)

open Geometry in
theorem compact_period_of_boundary (F : Equation) (B : ∀ k, 0 < k → k ≤ 3 → Boundary (Solid F) k)
    (P : Plane F)
    (span : ∀ f : Functionals F, ∃ g h : P, ∀ x, f x = g.val x + star (h.val x))
    (direct : ∀ g h : P, (∀ x, g.val x + star (h.val x) = 0) → g = 0) :
    ∃ (n : ℕ) (L : Submodule ℤ (Fin n → ℂ)), DiscreteTopology L ∧
      CompactSpace ((Fin n → ℂ) ⧸ L) ∧
      Nonempty (PeriodQuotient P ≃ₗ[ℤ] ((Fin n → ℂ) ⧸ L)) := by
  let := middle_finite F B
  exact compact_period_model P span direct

end
end PeriodFibres.Quartic.Homology
