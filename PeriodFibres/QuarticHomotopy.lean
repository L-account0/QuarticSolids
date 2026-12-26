module

public import PeriodFibres.QuarticFlags

@[expose] public section

namespace PeriodFibres.Quartic.Homology.Subdivision
noncomputable section
open MV CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology
variable {n : ℕ} {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace W] {S : Set X} {T : Set Y} {U : Set W}

abbrev model (n : ℕ) := stdSimplex ℝ (Index n)

lemma model_exact (n : ℕ) : (C (model n.succ)).ExactAt n.succ := by
  rw [exactAt_iff_isZero_homology]
  let : ContractibleSpace (Δ n.succ) :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨_,(stdSimplex.vertex (0 : Index n.succ)).property⟩
  obtain ⟨x,⟨h⟩⟩ := id_nullhomotopic (Δ n.succ)
  let a := TopCat.ofHom (ContinuousMap.const (Δ n.succ) ())
  let b := TopCat.ofHom (ContinuousMap.const Unit x)
  have hom : TopCat.Homotopy (𝟙 (TopCat.of (Δ n.succ))) (a ≫ b) := h
  have eq : (H n.succ).map (𝟙 (TopCat.of (Δ n.succ))) = (H n.succ).map (a ≫ b) :=
    hom.congr_homologyMap_singularChainComplexFunctor Z n.succ
  have hz : IsZero (groupAt n.succ Unit) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat ℤ)
      n.succ Z (TopCat.of Unit) (Nat.succ_ne_zero _)
  rw [(H n.succ).map_id,(H n.succ).map_comp,hz.eq_of_src ((H n.succ).map b) 0,comp_zero] at eq
  rw [IsZero.iff_id_eq_zero]
  exact eq

lemma lift_Z {B D E : ModuleCat.{0} ℤ} (f : B ⟶ D) (g : D ⟶ E)
    (ex : ∀ y : D, g y = 0 → ∃ x : B, f x = y)
    (z : Z ⟶ D) (hz : z ≫ g = 0) : ∃ w : Z ⟶ B, w ≫ f = z := by
  obtain ⟨x,hx⟩ := ex (z 1) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hz) 1)
  refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ B x),?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp [hx, ModuleCat.hom_comp, LinearMap.toSpanSingleton_apply]
  exact @one_smul ℤ D _ D.isModule.toMulAction _

lemma fill (z : Z ⟶ (C (model (n+1))).X (n+1))
    (hz : z ≫ (C (model (n+1))).d (n+1) n = 0) :
    ∃ w : Z ⟶ (C (model (n+1))).X (n+2), w ≫ (C (model (n+1))).d (n+2) (n+1) = z := by
  have ex := (ShortComplex.moduleCat_exact_iff _).mp ((exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp)).mp (model_exact n))
  exact lift_Z _ _ ex z hz

def mapC (f : ContinuousMap S T) : C S ⟶ C T := chains.map (TopCat.ofHom f)

def post (f : ContinuousMap S T) (x : simplex S n) : simplex T n :=
  (simplexEquiv T n).symm (f.comp (simplexEquiv S n x))

lemma post_apply (f : ContinuousMap S T) (x : simplex S n) (p : Δ n) :
    simplexEquiv T n (post f x) p = f (simplexEquiv S n x p) := by
  rw [post,Equiv.apply_symm_apply]
  rfl

lemma gen_mapC (f : ContinuousMap S T) (x : simplex S n) :
    gen x ≫ (mapC f).f n = gen (post f x) := by
  have e : (TopCat.toSSet.map (TopCat.ofHom f)).app _ x = post f x := by
    apply (simplexEquiv T n).injective
    apply ContinuousMap.ext
    intro p
    rw [post_apply]
    rfl
  rw [← e]
  exact SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (TopCat.ofHom f)) Z x

structure Op (n m : ℕ) where
  app : ∀ {X : Type} [TopologicalSpace X] (S : Set X), (C S).X n ⟶ (C S).X m
  nat : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {T : Set Y} (f : ContinuousMap S T),
    app S ≫ (mapC f).f m = (mapC f).f n ≫ app T

def induce {m : ℕ} (w : Z ⟶ (C (model n)).X m) : Op n m where
  app S := Sigma.desc fun x : simplex S n => w ≫ (mapC (S := model n) (simplexEquiv S n x)).f m
  nat := by
    intro X Y _ _ S T f
    apply Sigma.hom_ext
    intro x
    change gen x ≫ _ = gen x ≫ _
    erw [← Category.assoc,← Category.assoc,gen_mapC]
    unfold gen
    erw [Sigma.ι_comp_desc,Sigma.ι_comp_desc]
    rw [Category.assoc,← comp_f,post,Equiv.apply_symm_apply]
    unfold mapC
    rw [← chains.map_comp]
    rfl

lemma gen_induce {m : ℕ} (w : Z ⟶ (C (model n)).X m) (x : simplex S n) :
    gen x ≫ (induce w).app S = w ≫ (mapC (S := model n) (simplexEquiv S n x)).f m :=
  Sigma.ι_comp_desc _ _

def universal (n : ℕ) : simplex (model n) n :=
  (simplexEquiv _ _).symm (ContinuousMap.id _)

lemma universal_post (x : simplex S n) :
    post (S := model n) (simplexEquiv S n x) (universal n) = x := by
  apply (simplexEquiv S n).injective
  apply ContinuousMap.ext
  intro p
  rw [post_apply,universal,Equiv.apply_symm_apply]
  rfl

lemma primitive (r : Op (n+1) (n+1))
    (cycle : r.app (model (n+1)) ≫ (C (model (n+1))).d (n+1) n = 0) :
    ∃ h : Op (n+1) (n+2), ∀ {X : Type} [TopologicalSpace X] (S : Set X),
      h.app S ≫ (C S).d (n+2) (n+1) = r.app S := by
  obtain ⟨w,hw⟩ := fill (gen (universal (n+1)) ≫ r.app _) (by
    rw [Category.assoc,cycle,comp_zero])
  refine ⟨induce w,?_⟩
  intro X _ S
  apply Sigma.hom_ext
  intro x
  change gen x ≫ _ = gen x ≫ _
  rw [← Category.assoc,gen_induce,Category.assoc,HomologicalComplex.Hom.comm,
    ← Category.assoc,hw,Category.assoc,r.nat,← Category.assoc,gen_mapC,universal_post]

lemma sd_natural (f : ContinuousMap S T) (n : ℕ) :
    sd S n ≫ (mapC f).f n = (mapC f).f n ≫ sd T n := by
  apply Sigma.hom_ext
  intro x
  change gen x ≫ _ = gen x ≫ _
  rw [← Category.assoc,gen_sd,← Category.assoc,gen_mapC,gen_sd]
  simp only [Preadditive.sum_comp,Preadditive.zsmul_comp,gen_mapC]
  apply Finset.sum_congr rfl
  intro σ _
  have e : post f (restrict x [σ]) = restrict (post f x) [σ] := by
    apply (simplexEquiv T n).injective
    apply ContinuousMap.ext
    intro p
    rw [post_apply,restrict_apply,restrict_apply,post_apply]
  rw [e]

lemma sd_zero (S : Set X) : sd S 0 = 𝟙 _ := by
  apply Sigma.hom_ext
  intro x
  change gen x ≫ _ = gen x ≫ _
  rw [gen_sd,Category.comp_id,Finset.sum_eq_single (1 : Order 0)]
  · have e : restrict x [1] = x := by
      apply (simplexEquiv S 0).injective
      apply ContinuousMap.ext
      intro p
      rw [restrict_apply]
      exact congrArg (simplexEquiv S 0 x) ((weightsHomeo 0).symm.injective (Subsingleton.elim _ _))
    simp [e,sign]
  · intro σ _ h
    exact (h (Equiv.ext fun k => Fin.ext (by unfold Index at *; omega))).elim
  · simp

def residual (u : Op n (n+1)) : Op (n+1) (n+1) where
  app S := sd S (n+1) - 𝟙 _ - (C S).d (n+1) n ≫ u.app S
  nat := by
    intro X Y _ _ S T f
    simp only [Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,Category.comp_id,
      Category.assoc,sd_natural,u.nat,HomologicalComplex.Hom.comm_assoc]

structure Stage (n : ℕ) where
  op : Op n (n+1)
  cycles : ∀ {X : Type} [TopologicalSpace X] (S : Set X),
    (residual op).app S ≫ (C S).d (n+1) n = 0

lemma next_cycle (u : Op n (n+1)) (S : Set X) :
    (residual u).app S ≫ (C S).d (n+1) n =
      (C S).d (n+1) n ≫ (sd S n - 𝟙 _ - u.app S ≫ (C S).d (n+1) n) := by
  simp only [residual,Preadditive.sub_comp,Preadditive.comp_sub,Category.assoc,
    Category.id_comp,Category.comp_id,sd_comm]

def first : Stage 0 where
  op := { app := fun _ => 0, nat := by intros; simp }
  cycles := by
    intro X _ S
    rw [next_cycle,sd_zero]
    simp

def Stage.next (s : Stage n) : Stage (n+1) where
  op := (primitive (residual s.op) (s.cycles _)).choose
  cycles := by
    intro X _ S
    rw [next_cycle,(primitive (residual s.op) (s.cycles _)).choose_spec S]
    simp only [residual,sub_sub_cancel,← Category.assoc,d_comp_d,zero_comp]

def stage : (n : ℕ) → Stage n
  | 0 => first
  | n+1 => (stage n).next

abbrev prism (S : Set X) (n : ℕ) := (stage n).op.app S

lemma prism_comm (S : Set X) (n : ℕ) :
    prism S (n+1) ≫ (C S).d (n+2) (n+1) =
      sd S (n+1) - 𝟙 _ - (C S).d (n+1) n ≫ prism S n :=
  (primitive (residual (stage n).op) ((stage n).cycles _)).choose_spec S

section Relative
variable (P Q : Set X)

lemma prism_incl (a : P ⊆ Q) (n : ℕ) :
    (incl a).f n ≫ prism Q n = prism P n ≫ (incl a).f (n+1) :=
  ((stage n).op.nat (ContinuousMap.inclusion a)).symm

lemma prism_small (n : ℕ) :
    (MV.compare P Q).f n ≫ prism (P ∪ Q) n ≫ (quotientMap P Q).f (n+1) = 0 := by
  apply (cancel_epi ((MV.π P Q).f n)).mp
  rw [← Category.assoc,← comp_f,compare_π,comp_zero]
  have l : incl Set.subset_union_left ≫ quotientMap P Q = 0 := by
    have e : left P Q ≫ MV.compare P Q = incl Set.subset_union_left := by
      rw [left,Category.assoc,compare_π,sumMap,biprod.inl_desc]
    rw [← e,Category.assoc,cokernel.condition,comp_zero]
  have r : incl Set.subset_union_right ≫ quotientMap P Q = 0 := by
    have e : right P Q ≫ MV.compare P Q = incl Set.subset_union_right := by
      rw [right,Category.assoc,compare_π,sumMap,biprod.inr_desc]
    rw [← e,Category.assoc,cokernel.condition,comp_zero]
  have decom : sumMap P Q =
      biprod.fst ≫ incl Set.subset_union_left + biprod.snd ≫ incl Set.subset_union_right :=
    biprod.desc_eq
  rw [decom,add_f_apply,comp_f,comp_f,Preadditive.add_comp,Category.assoc,Category.assoc,
    ← Category.assoc _ (prism _ _),prism_incl,Category.assoc,← comp_f,l,zero_f,
    comp_zero,comp_zero,zero_add,← Category.assoc _ (prism _ _),prism_incl,Category.assoc,
    ← comp_f,r,zero_f,comp_zero,comp_zero]

lemma descend_prism (n : ℕ) : ∃ k : (relative P Q).X n ⟶ (relative P Q).X (n+1),
    (quotientMap P Q).f n ≫ k = prism (P ∪ Q) n ≫ (quotientMap P Q).f (n+1) := by
  let E := HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n
  have ex := (ShortComplex.cokernelSequence_exact (MV.compare P Q)).map E
  have : Epi ((ShortComplex.cokernelSequence (MV.compare P Q)).map E).g := by
    change Epi ((cokernel.π (MV.compare P Q)).f n)
    infer_instance
  exact ex.desc' _ (prism_small P Q n)

abbrev relPrism (n : ℕ) := (descend_prism P Q n).choose
lemma relPrism_eq (n : ℕ) : (quotientMap P Q).f n ≫ relPrism P Q n =
    prism (P ∪ Q) n ≫ (quotientMap P Q).f (n+1) := (descend_prism P Q n).choose_spec

lemma rel_comm (n : ℕ) :
    (relativeSd P Q).f (n+1) =
      (relative P Q).d (n+1) n ≫ relPrism P Q n +
      relPrism P Q (n+1) ≫ (relative P Q).d (n+2) (n+1) + 𝟙 _ := by
  apply (cancel_epi ((quotientMap P Q).f (n+1))).mp
  rw [← comp_f,descends,comp_f,Preadditive.comp_add,Preadditive.comp_add,Category.comp_id,
    HomologicalComplex.Hom.comm_assoc,relPrism_eq,← Category.assoc _ (relPrism _ _ _),
    relPrism_eq,Category.assoc,HomologicalComplex.Hom.comm,← Category.assoc _ ((C _).d _ _),
    prism_comm,Preadditive.sub_comp,Preadditive.sub_comp,Category.id_comp,Category.assoc]
  change sd (P ∪ Q) (n+1) ≫ _ = _
  abel

lemma rel_zero : (relativeSd P Q).f 0 = relPrism P Q 0 ≫ (relative P Q).d 1 0 + 𝟙 _ := by
  apply (cancel_epi ((quotientMap P Q).f 0)).mp
  rw [← comp_f,descends,comp_f,Preadditive.comp_add,Category.comp_id,
    ← Category.assoc,relPrism_eq]
  change sd (P ∪ Q) 0 ≫ _ = (0 ≫ _) ≫ _ + _
  rw [sd_zero,Category.id_comp,zero_comp,zero_comp,zero_add]

def shift (i j : ℕ) : (relative P Q).X i ⟶ (relative P Q).X j :=
  if h : i+1 = j then relPrism P Q i ≫ eqToHom (by rw [h]) else 0

lemma shift_eq (i : ℕ) : shift P Q i (i+1) = relPrism P Q i := by simp [shift]

def homotopy : Homotopy (relativeSd P Q) (𝟙 _) where
  hom := shift P Q
  zero := by
    intro i j h
    change ¬ i+1 = j at h
    simp [shift,h]
  comm := by
    intro i
    rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (i+1) i from rfl),shift_eq,id_f]
    cases i with
    | zero => rw [Homotopy.dNext_zero_chainComplex,zero_add,rel_zero]
    | succ n =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),shift_eq]
      exact rel_comm P Q n

end Relative

open Geometry in
theorem middle_finite_unconditional (F : Equation) : Module.Finite ℤ (middle F) :=
  finite_of_homotopy F fun P Q _ _ => ⟨homotopy P Q⟩

end
end PeriodFibres.Quartic.Homology.Subdivision
