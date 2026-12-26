module

public import PeriodFibres.QuarticFiniteness
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Topology.Category.TopCat.EpiMono

@[expose] public section

namespace PeriodFibres.Quartic.Homology.MV
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex

abbrev Ch := ChainComplex (ModuleCat.{0} ℤ) ℕ
abbrev chains : TopCat.{0} ⥤ Ch :=
  (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

variable {X : Type} [TopologicalSpace X] {S T U V : Set X}

abbrev C (S : Set X) := chains.obj (TopCat.of S)
def incl (h : S ⊆ T) : C S ⟶ C T :=
  chains.map (TopCat.ofHom (ContinuousMap.inclusion h))

instance (h : S ⊆ T) : Mono (incl h) := by
  let f := TopCat.ofHom (ContinuousMap.inclusion h)
  have : Mono f := (TopCat.mono_iff_injective f).mpr (Set.inclusion_injective h)
  exact chains.map_mono f

@[reassoc]
lemma incl_comp (a : S ⊆ T) (b : T ⊆ U) : incl a ≫ incl b = incl (a.trans b) :=
  (chains.map_comp _ _).symm

def difference (S T : Set X) : C (S ∩ T) ⟶ C S ⊞ C T :=
  biprod.lift (incl Set.inter_subset_left) (-incl Set.inter_subset_right)

instance (S T : Set X) : Mono (difference S T) :=
  mono_of_mono_fac (show difference S T ≫ biprod.fst =
    incl Set.inter_subset_left from biprod.lift_fst _ _)

def sumMap (S T : Set X) : C S ⊞ C T ⟶ C (S ∪ T) :=
  biprod.desc (incl Set.subset_union_left) (incl Set.subset_union_right)

lemma cancel (S T : Set X) : difference S T ≫ sumMap S T = 0 := by
  rw [difference,sumMap,biprod.lift_desc,Preadditive.neg_comp,incl_comp,incl_comp]
  exact add_neg_cancel _

abbrev small (S T : Set X) := cokernel (difference S T)
abbrev π (S T : Set X) : C S ⊞ C T ⟶ small S T := cokernel.π _
def compare (S T : Set X) : small S T ⟶ C (S ∪ T) :=
  cokernel.desc _ _ (cancel S T)

@[reassoc]
lemma compare_π (S T : Set X) : π S T ≫ compare S T = sumMap S T :=
  cokernel.π_desc _ _ _

abbrev seq (S T : Set X) := ShortComplex.cokernelSequence (difference S T)

theorem exactSeq (S T : Set X) : (seq S T).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := inferInstanceAs (Mono (difference S T))

variable (a : S ⊆ U) (b : T ⊆ V)

lemma diff_nat : incl (Set.inter_subset_inter a b) ≫ difference U V =
    difference S T ≫ biprod.map (incl a) (incl b) := by
  apply biprod.hom_ext <;> simp [difference,incl_comp]

def smallMap (a : S ⊆ U) (b : T ⊆ V) : small S T ⟶ small U V :=
  cokernel.map _ _ _ _ (diff_nat a b)

lemma π_nat : π S T ≫ smallMap a b = biprod.map (incl a) (incl b) ≫ π U V :=
  cokernel.π_desc _ _ _

def seqMap (a : S ⊆ U) (b : T ⊆ V) : seq S T ⟶ seq U V :=
  ShortComplex.homMk (incl (Set.inter_subset_inter a b))
    (biprod.map (incl a) (incl b)) (smallMap a b) (diff_nat a b) (π_nat a b).symm

lemma compare_nat : smallMap a b ≫ compare U V =
    compare S T ≫ incl (Set.union_subset_union a b) := by
  apply (cancel_epi (π S T)).mp
  rw [← Category.assoc,π_nat,Category.assoc,compare_π,compare_π_assoc]
  apply biprod.hom_ext' <;> simp [sumMap,incl_comp]

variable {n : ℕ}

lemma down (hn : 0 < n) : (ComplexShape.down ℕ).Rel n (n-1) := by
  change n - 1 + 1 = n
  omega

def smallBoundary (S T : Set X) (hn : 0 < n) :
    (small S T).homology n ⟶ (C (S ∩ T)).homology (n-1) :=
  (exactSeq S T).δ _ _ (down hn)

lemma small_natural (hn : 0 < n) :
    smallBoundary S T hn ≫ homologyMap (incl (Set.inter_subset_inter a b)) (n-1) =
    homologyMap (smallMap a b) n ≫ smallBoundary U V hn :=
  HomologySequence.δ_naturality (seqMap a b) (exactSeq S T) (exactSeq U V) _ _ (down hn)

lemma small_exact (S T : Set X) (hn : 0 < n) :
    LinearMap.ker (smallBoundary S T hn).hom ≤
      LinearMap.range (homologyMap (π S T) n).hom :=
  (ShortComplex.moduleCat_exact_iff_ker_sub_range _).mp
    ((exactSeq S T).homology_exact₃ _ _ (down hn))

private lemma add_range {A B C D : ModuleCat.{0} ℤ} (f : A ⟶ B) (g : A ⟶ C)
    (u : B ⟶ D) (v : C ⟶ D) :
    (f ≫ u + g ≫ v).hom.range ≤ u.hom.range ⊔ v.hom.range := by
  rintro _ ⟨x,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,⟨f x,rfl⟩,_,⟨g x,rfl⟩,rfl⟩

lemma sum_range (S T : Set X) (n : ℕ) :
    LinearMap.range (homologyMap (sumMap S T) n).hom ≤
      (inc n (Set.subset_union_left (s := S) (t := T))).range ⊔
      (inc n (Set.subset_union_right (s := S) (t := T))).range := by
  rw [sumMap,biprod.desc_eq,homologyMap_add,homologyMap_comp,homologyMap_comp]
  exact add_range (homologyMap (biprod.fst : C S ⊞ C T ⟶ C S) n)
    (homologyMap (biprod.snd : C S ⊞ C T ⟶ C T) n)
    (homologyMap (incl Set.subset_union_left) n) (homologyMap (incl Set.subset_union_right) n)

/-- Comparison with all singular chains. Only the specified degree is required. -/
abbrev Excision (X : Type) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ (S T : Set X), IsOpen S → IsOpen T → IsIso (homologyMap (compare S T) n)

def connecting (hn : 0 < n) (ex : Excision X n) (S T : Set X) (hs : IsOpen S) (ht : IsOpen T) :
    (C (S ∪ T)).homology n ⟶ (C (S ∩ T)).homology (n-1) :=
  let := ex S T hs ht
  inv (homologyMap (compare S T) n) ≫ smallBoundary S T hn

lemma connecting_nat (hn : 0 < n) (ex : Excision X n)
    (hs : IsOpen S) (ht : IsOpen T) (hu : IsOpen U) (hv : IsOpen V) :
    homologyMap (incl (Set.union_subset_union a b)) n ≫ connecting hn ex U V hu hv =
    connecting hn ex S T hs ht ≫ homologyMap (incl (Set.inter_subset_inter a b)) (n-1) := by
  let := ex S T hs ht
  let := ex U V hu hv
  apply (cancel_epi (homologyMap (compare S T) n)).mp
  dsimp only [connecting]
  rw [← Category.assoc,← homologyMap_comp,← compare_nat a b,homologyMap_comp,
    Category.assoc,IsIso.hom_inv_id_assoc,Category.assoc (inv _),IsIso.hom_inv_id_assoc,← small_natural a b]

lemma connecting_exact (hn : 0 < n) (ex : Excision X n)
    (hs : IsOpen S) (ht : IsOpen T) :
    LinearMap.ker (connecting hn ex S T hs ht).hom ≤
      (inc n (Set.subset_union_left (s := S) (t := T))).range ⊔
      (inc n (Set.subset_union_right (s := S) (t := T))).range := by
  let := ex S T hs ht
  intro x hx
  let q := homologyMap (compare S T) n
  have h : inv q x ∈ LinearMap.ker (smallBoundary S T hn).hom := hx
  obtain ⟨y,hy⟩ := small_exact S T hn h
  apply sum_range S T n
  refine ⟨y,?_⟩
  rw [← compare_π,homologyMap_comp]
  change q ((homologyMap (π S T) n).hom y) = x
  rw [hy]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (IsIso.inv_hom_id q)) x

def boundary (hn : 0 < n) (ex : Excision X n) : Boundary X n where
  δ S T hs ht := (connecting hn ex S T hs ht).hom
  exactAt _ _ hs ht := connecting_exact hn ex hs ht
  natural _ _ _ _ hs ht hu hv i j :=
    congrArg ModuleCat.Hom.hom (connecting_nat i j hn ex hs ht hu hv)

/-- Relative chains modulo chains coming from either member of the cover. -/
abbrev relative (S T : Set X) := cokernel (compare S T)

/-- Each chain may require a different number of subdivisions. -/
def Shrinks (Q : Ch) (n : ℕ) : Prop :=
  ∀ x : Q.X n, ∃ f : Q ⟶ Q, Nonempty (Homotopy f (𝟙 Q)) ∧ f.f n x = 0

private lemma at_element {A B : ModuleCat.{0} ℤ} {f g : A ⟶ B} (h : f = g) (x : A) :
    f x = g x := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x

theorem acyclic {Q : Ch} (shrink : Shrinks Q n) : IsZero (Q.homology n) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  suffices z : ∀ x : Q.homology n, x = 0 from ⟨fun x y => (z x).trans (z y).symm⟩
  intro x
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective (Q.homologyπ n)).mp inferInstance x
  obtain ⟨f,⟨h⟩,hf⟩ := shrink (Q.iCycles n y)
  have cy : cyclesMap f n y = 0 := by
    apply (ModuleCat.mono_iff_injective (Q.iCycles n)).mp inferInstance
    rw [map_zero]
    exact (at_element (cyclesMap_i f n) y).trans hf
  have eq := homologyπ_naturality f n
  rw [h.homologyMap_eq,homologyMap_id,Category.comp_id] at eq
  have hy := at_element eq y
  change Q.homologyπ n y = Q.homologyπ n (cyclesMap f n y) at hy
  rwa [cy,map_zero] at hy

theorem comparison_iso (S T : Set X) (mono : Mono (compare S T))
    (h : Shrinks (relative S T) n) (h' : Shrinks (relative S T) (n+1)) :
    IsIso (homologyMap (compare S T) n) := by
  have ses : (ShortComplex.cokernelSequence (compare S T)).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := mono }
  have : Mono (homologyMap (compare S T) n) :=
    (ses.homology_exact₁ (n+1) n rfl).mono_g ((acyclic h').eq_of_src _ _)
  have : Epi (homologyMap (compare S T) n) :=
    (ses.homology_exact₂ n).epi_f ((acyclic h).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

abbrev simplex (S : Set X) (n : ℕ) :=
  (TopCat.toSSet.obj (TopCat.of S)).obj (Opposite.op (SimplexCategory.mk n))

abbrev push (a : S ⊆ U) (n : ℕ) : simplex S n → simplex U n :=
  (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion a))).app _

/-- Identify Mathlib's finitely supported weights with ordinary coordinates
on a finite standard simplex. -/
def weightsHomeo (n : ℕ) :
    Convexity.StdSimplex ℝ (Fin (n+1)) ≃ₜ stdSimplex ℝ (Fin (n+1)) := by
  let e : Convexity.StdSimplex ℝ (Fin (n+1)) ≃ stdSimplex ℝ (Fin (n+1)) :=
    { toFun := fun w => ⟨w.weights,w.nonneg,w.total_of_fintype⟩
      invFun := fun v =>
        { weights := Finsupp.equivFunOnFinite.symm v.val
          nonneg := by intro i; simpa using v.property.1 i
          total := by simpa [Finsupp.sum_fintype] using v.property.2 }
      left_inv := by intro w; ext i; simp
      right_inv := by intro v; ext i; simp }
  exact Continuous.homeoOfEquivCompactToT2 (f := e)
    ((continuous_pi (fun i => Convexity.StdSimplex.continuous_weights_apply ℝ i)).subtype_mk _)

abbrev simplexEquiv (S : Set X) (n : ℕ) :=
  (TopCat.toSSetObjEquiv (TopCat.of S) (Opposite.op (SimplexCategory.mk n))).trans
    ((weightsHomeo n).arrowCongr (Homeomorph.refl S)).toEquiv

lemma push_val (x : simplex S n) (p : stdSimplex ℝ (Fin (n+1))) :
    simplexEquiv U n (push a n x) p = Set.inclusion a (simplexEquiv S n x p) := rfl

lemma push_inj (a : S ⊆ U) (n : ℕ) : Function.Injective (push a n) := by
  intro x y h
  apply (simplexEquiv S n).injective
  ext p
  exact congrArg (fun z => (simplexEquiv U n z p).val) h

lemma overlap (x : simplex S n) (y : simplex T n)
    (h : push (Set.subset_union_left (s := S) (t := T)) n x =
      push Set.subset_union_right n y) :
    ∃ z : simplex (S ∩ T) n, push Set.inter_subset_left n z = x ∧
      push Set.inter_subset_right n z = y := by
  have e (p : stdSimplex ℝ (Fin (n+1))) :
      (simplexEquiv S n x p).val = (simplexEquiv T n y p).val :=
    congrArg (fun z => (simplexEquiv (S ∪ T) n z p).val) h
  let w : ContinuousMap (stdSimplex ℝ (Fin (n+1))) (↥(S ∩ T : Set X)) :=
    ⟨fun p => ⟨(simplexEquiv S n x p).val,(simplexEquiv S n x p).property,
      (e p).symm ▸ (simplexEquiv T n y p).property⟩,
      (continuous_subtypeVal.comp (simplexEquiv S n x).continuous).subtype_mk _⟩
  refine ⟨(simplexEquiv (S ∩ T) n).symm w,?_,?_⟩
  · apply (simplexEquiv S n).injective
    apply ContinuousMap.ext
    intro p
    rw [push_val,Equiv.apply_symm_apply]
    rfl
  · apply (simplexEquiv T n).injective
    apply ContinuousMap.ext
    intro p
    rw [push_val,Equiv.apply_symm_apply]
    exact Subtype.ext (e p)

abbrev Z := ModuleCat.of ℤ ℤ
def gen (x : simplex S n) : Z ⟶ (C S).X n :=
  Sigma.ι (fun _ : simplex S n => Z) x

lemma gen_incl (x : simplex S n) : gen x ≫ (incl a).f n = gen (push a n x) :=
  SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion a))) Z x

private lemma extend_pair {A B D E : Type} [Nonempty E]
    {i : A → D} {j : B → D} (hi : Function.Injective i) (hj : Function.Injective j)
    (f : A → E) (g : B → E) (h : ∀ x y, i x = j y → f x = g y) :
    ∃ k : D → E, (∀ x, k (i x) = f x) ∧ (∀ y, k (j y) = g y) := by
  classical
  let k := fun z => if hz : ∃ x, i x = z then f hz.choose else Function.extend j g (fun _ => Classical.arbitrary E) z
  refine ⟨k,fun x => ?_,fun y => ?_⟩
  · unfold k
    rw [dif_pos (show ∃ t, i t = i x from ⟨x,rfl⟩)]
    exact congrArg f (hi (Exists.choose_spec (show ∃ t, i t = i x from ⟨x,rfl⟩)))
  · unfold k
    split
    · rename_i hz
      exact h _ _ hz.choose_spec
    · exact hj.extend_apply _ _ _

private lemma extend_chains (S T : Set X) (n : ℕ) {Y : ModuleCat.{0} ℤ}
    (f : (C S).X n ⟶ Y) (g : (C T).X n ⟶ Y)
    (eq : (incl (Set.inter_subset_left (s := S) (t := T))).f n ≫ f =
      (incl Set.inter_subset_right).f n ≫ g) :
    ∃ k : (C (S ∪ T)).X n ⟶ Y,
      (incl Set.subset_union_left).f n ≫ k = f ∧ (incl Set.subset_union_right).f n ≫ k = g := by
  have he (x : simplex S n) (y : simplex T n)
      (h : push (Set.subset_union_left (s := S) (t := T)) n x = push Set.subset_union_right n y) :
      gen x ≫ f = gen y ≫ g := by
    obtain ⟨z,rfl,rfl⟩ := overlap x y h
    rw [← gen_incl,← gen_incl,Category.assoc,Category.assoc,eq]
  obtain ⟨k,hf,hg⟩ := extend_pair (push_inj (Set.subset_union_left (s := S) (t := T)) n)
    (push_inj Set.subset_union_right n) (fun x => gen x ≫ f) (fun y => gen y ≫ g) he
  refine ⟨Sigma.desc k,?_,?_⟩
  · apply Sigma.hom_ext
    intro x
    change gen x ≫ _ = gen x ≫ f
    erw [← Category.assoc,gen_incl]
    exact (Sigma.ι_desc k (push Set.subset_union_left n x)).trans (hf x)
  · apply Sigma.hom_ext
    intro y
    change gen y ≫ _ = gen y ≫ g
    erw [← Category.assoc,gen_incl]
    exact (Sigma.ι_desc k (push Set.subset_union_right n y)).trans (hg y)

abbrev left (S T : Set X) : C S ⟶ small S T := biprod.inl ≫ π S T
abbrev right (S T : Set X) : C T ⟶ small S T := biprod.inr ≫ π S T

lemma agree (S T : Set X) : incl Set.inter_subset_left ≫ left S T =
    incl Set.inter_subset_right ≫ right S T := by
  have h : (incl Set.inter_subset_left ≫ (biprod.inl : C S ⟶ C S ⊞ C T) +
      (-incl Set.inter_subset_right) ≫ biprod.inr) ≫ π S T = 0 := by
    rw [← biprod.lift_eq]
    exact cokernel.condition (difference S T)
  rw [Preadditive.add_comp,Preadditive.neg_comp,
    Preadditive.neg_comp,add_neg_eq_zero] at h
  simp only [Category.assoc] at h
  exact h

theorem split_degree (S T : Set X) (n : ℕ) :
    ∃ k, (compare S T).f n ≫ k = 𝟙 _ := by
  let E := HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n
  have h := congrArg (fun f => E.map f) (agree S T)
  simp only [E.map_comp] at h
  obtain ⟨k,hk,hl⟩ := extend_chains S T n ((left S T).f n) ((right S T).f n) h
  refine ⟨k,?_⟩
  apply (cancel_epi ((π S T).f n)).mp
  rw [← Category.assoc,← comp_f,compare_π,Category.comp_id]
  have decom : sumMap S T =
      biprod.fst ≫ incl Set.subset_union_left + biprod.snd ≫ incl Set.subset_union_right :=
    biprod.desc_eq
  have total : (biprod.fst ≫ left S T) + (biprod.snd ≫ right S T) = π S T := by
    rw [left,right,← Category.assoc,← Category.assoc,← Preadditive.add_comp,
      biprod.total,Category.id_comp]
  change E.map (sumMap S T) ≫ k = E.map (π S T)
  erw [decom,E.map_add,E.map_comp,E.map_comp,Preadditive.add_comp,Category.assoc,
    Category.assoc]
  erw [hk,hl]
  have ht := congrArg (fun f => E.map f) total
  simp only [E.map_add,E.map_comp] at ht
  exact ht

instance compare_mono (S T : Set X) : Mono (compare S T) := by
  apply mono_of_mono_f
  intro n
  obtain ⟨k,h⟩ := split_degree S T n
  exact mono_of_mono_fac h

open Geometry in
theorem finite_of_subdivision (F : Equation)
    (subdivide : ∀ S T : Set (Solid F), IsOpen S → IsOpen T →
      ∀ k, 1 ≤ k → k ≤ 4 → Shrinks (relative S T) k) :
    Module.Finite ℤ (middle F) := by
  apply middle_finite
  intro k hk h3
  apply boundary hk
  intro S T hs ht
  exact comparison_iso S T (compare_mono S T) (subdivide S T hs ht k hk (by omega))
    (subdivide S T hs ht (k+1) (by omega) (by omega))

open Filter

abbrev quotientMap (S T : Set X) : C (S ∪ T) ⟶ relative S T :=
  cokernel.π (compare S T)

private lemma eventual_of_epi {R : Type} [CommRing R] (I : Type)
    (Z : ModuleCat.{0} R) {A : ModuleCat.{0} R}
    (p : (∐ fun _ : I => Z) ⟶ A) (hp : Epi p) (d : ℕ → (A ⟶ A))
    (h : ∀ i, ∀ᶠ m in atTop, Sigma.ι (fun _ : I => Z) i ≫ p ≫ d m = 0)
    (x : A) : ∀ᶠ m in atTop, d m x = 0 := by
  let L : Submodule R A :=
    { carrier := {y | ∀ᶠ m in atTop, d m y = 0}
      zero_mem' := Eventually.of_forall (fun m => map_zero _)
      add_mem' := by
        intro a b ha hb
        filter_upwards [ha,hb] with m h₁ h₂
        rw [map_add,h₁,h₂,zero_add]
      smul_mem' := by
        intro a y hy
        filter_upwards [hy] with m hm
        rw [map_smul,hm,smul_zero] }
  let q : A ⟶ ModuleCat.of R (A ⧸ L) := ModuleCat.ofHom L.mkQ
  have kill : q = 0 := by
    apply (cancel_epi p).mp
    rw [comp_zero]
    apply Sigma.hom_ext
    intro i
    rw [comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply (Submodule.Quotient.mk_eq_zero L).mpr
    change ∀ᶠ m in atTop, d m (p (Sigma.ι (fun _ : I => Z) i z)) = 0
    filter_upwards [h i] with m hm
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hm) z
  exact (Submodule.Quotient.mk_eq_zero L).mp
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom kill) x)

/-- Allow different subdivision thresholds for different generators. -/
theorem shrinks_of_generators (S T : Set X) (n : ℕ)
    (f : ℕ → (relative S T ⟶ relative S T))
    (ht : ∀ m, Nonempty (Homotopy (f m) (𝟙 _)))
    (eventual : ∀ σ : simplex (S ∪ T) n, ∀ᶠ m in atTop,
      gen σ ≫ (quotientMap S T).f n ≫ (f m).f n = 0) :
    Shrinks (relative S T) n := by
  intro x
  have hp : Epi ((quotientMap S T).f n) := by unfold quotientMap; infer_instance
  have hx := eventual_of_epi (simplex (S ∪ T) n) Z ((quotientMap S T).f n) hp
    (fun m => (f m).f n) eventual x
  obtain ⟨m,hm⟩ := (show ∀ᶠ m in atTop, (f m).f n x = 0 from hx).exists
  exact ⟨_,ht m,hm⟩

/-- A simplex already lying in either piece vanishes in relative chains. -/
lemma left_zero (S T : Set X) (x : simplex S n) :
    gen (push (Set.subset_union_left (s := S) (t := T)) n x) ≫ (quotientMap S T).f n = 0 := by
  have h : incl Set.subset_union_left ≫ quotientMap S T = 0 := by
    have e : left S T ≫ compare S T = incl Set.subset_union_left := by
      rw [left,Category.assoc,compare_π,sumMap,biprod.inl_desc]
    rw [← e,Category.assoc,cokernel.condition,comp_zero]
  rw [← gen_incl,Category.assoc,← comp_f,h]
  exact comp_zero

lemma right_zero (S T : Set X) (y : simplex T n) :
    gen (push (Set.subset_union_right (s := S) (t := T)) n y) ≫ (quotientMap S T).f n = 0 := by
  have h : incl Set.subset_union_right ≫ quotientMap S T = 0 := by
    have e : right S T ≫ compare S T = incl Set.subset_union_right := by
      rw [right,Category.assoc,compare_π,sumMap,biprod.inr_desc]
    rw [← e,Category.assoc,cokernel.condition,comp_zero]
  rw [← gen_incl,Category.assoc,← comp_f,h]
  exact comp_zero

open Geometry in
/-- The threshold may depend on both the dimension and the simplex. -/
theorem finite_of_generators (F : Equation)
    (subdivide : ∀ S T : Set (Solid F), IsOpen S → IsOpen T →
      ∃ f : ℕ → (relative S T ⟶ relative S T),
        (∀ m, Nonempty (Homotopy (f m) (𝟙 _))) ∧
        ∀ k, 1 ≤ k → k ≤ 4 → ∀ σ : simplex (S ∪ T) k, ∀ᶠ m in atTop,
          gen σ ≫ (quotientMap S T).f k ≫ (f m).f k = 0) :
    Module.Finite ℤ (middle F) := by
  apply finite_of_subdivision
  intro S T hs ht k hk hk'
  obtain ⟨f,htop,he⟩ := subdivide S T hs ht
  exact shrinks_of_generators S T k f htop (he k hk hk')

lemma lift_piece (a : S ⊆ U) (x : simplex U n)
    (h : ∀ p, (simplexEquiv U n x p).val ∈ S) :
    ∃ y : simplex S n, push a n y = x := by
  let w : ContinuousMap (stdSimplex ℝ (Fin (n+1))) S :=
    ⟨fun p => ⟨_, h p⟩,
      (continuous_subtypeVal.comp (simplexEquiv U n x).continuous).subtype_mk _⟩
  refine ⟨(simplexEquiv S n).symm w, ?_⟩
  apply (simplexEquiv U n).injective
  apply ContinuousMap.ext
  intro p
  rw [push_val,Equiv.apply_symm_apply]
  rfl

/-- One radius works for every restriction of this particular singular simplex. -/
theorem small_restriction (hs : IsOpen S) (ht : IsOpen T) (x : simplex (S ∪ T) n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p : stdSimplex ℝ (Fin (n+1)))
      (g : ContinuousMap (stdSimplex ℝ (Fin (n+1))) (stdSimplex ℝ (Fin (n+1)))),
      (∀ q, dist (g q) p < δ) →
      gen ((simplexEquiv (S ∪ T) n).symm ((simplexEquiv (S ∪ T) n x).comp g)) ≫
        (quotientMap S T).f n = 0 := by
  let f := simplexEquiv (S ∪ T) n x
  let c := fun b : Bool => (fun p => (f p).val) ⁻¹' (if b then S else T)
  have ho : ∀ b, IsOpen (c b) := by
    intro b
    apply IsOpen.preimage (continuous_subtypeVal.comp f.continuous)
    split <;> assumption
  have hc : Set.univ ⊆ ⋃ b, c b := by
    intro p _
    rcases (f p).property with h|h
    · exact Set.mem_iUnion.mpr ⟨true,h⟩
    · exact Set.mem_iUnion.mpr ⟨false,h⟩
  obtain ⟨δ,hd,H⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hc
  refine ⟨δ,hd,?_⟩
  intro p g hg
  obtain ⟨b,hb⟩ := H p (Set.mem_univ p)
  let y := (simplexEquiv (S ∪ T) n).symm (f.comp g)
  have h : ∀ q, (simplexEquiv (S ∪ T) n y q).val ∈ (if b then S else T) := by
    intro q
    rw [show simplexEquiv (S ∪ T) n y = f.comp g from Equiv.apply_symm_apply _ _]
    exact hb (Metric.mem_ball.mpr (hg q))
  change gen y ≫ _ = 0
  cases b
  · obtain ⟨z,hz⟩ := lift_piece (S := T) Set.subset_union_right y h
    rw [← hz,right_zero]
  · obtain ⟨z,hz⟩ := lift_piece (S := S) Set.subset_union_left y h
    rw [← hz,left_zero]

/-- A sum of restrictions with sufficiently small images is zero in the quotient.
The coefficients and number of terms can vary freely. -/
lemma shrinks_of_mesh (hs : IsOpen S) (ht : IsOpen T) (n : ℕ)
    (f : ℕ → (relative S T ⟶ relative S T))
    (htop : ∀ m, Nonempty (Homotopy (f m) (𝟙 _)))
    (mesh : ∀ x : simplex (S ∪ T) n, ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop,
      ∃ (r : ℕ) (a : Fin r → ℤ)
        (g : Fin r → ContinuousMap (stdSimplex ℝ (Fin (n+1))) (stdSimplex ℝ (Fin (n+1)))),
        (∀ i, ∃ p, ∀ q, dist (g i q) p < δ) ∧
        gen x ≫ (quotientMap S T).f n ≫ (f m).f n =
          ∑ i, a i • (gen ((simplexEquiv (S ∪ T) n).symm
            ((simplexEquiv (S ∪ T) n x).comp (g i))) ≫ (quotientMap S T).f n)) :
    Shrinks (relative S T) n := by
  apply shrinks_of_generators S T n f htop
  intro x
  obtain ⟨δ,hd,H⟩ := small_restriction hs ht x
  filter_upwards [mesh x δ hd] with m hm
  obtain ⟨r,a,g,hg,he⟩ := hm
  rw [he]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨p,hp⟩ := hg i
  rw [H p (g i) hp,smul_zero]

end
end PeriodFibres.Quartic.Homology.MV
