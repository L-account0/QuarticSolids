module

public import PeriodFibres.QuarticSubdivision

@[expose] public section

namespace PeriodFibres.Quartic.Homology.Subdivision
noncomputable section
open Finset Equiv
variable {n : ℕ}

def sign (σ : Order n) : ℤ := Perm.sign σ

def flip (i : Index n) (σ : Order (n+1)) : Order (n+1) :=
  σ * swap i.castSucc i.succ

lemma diff (i : Index n) : i.castSucc ≠ i.succ := ne_of_lt Fin.castSucc_lt_succ

lemma flip_face (i : Index n) (σ : Order (n+1)) (j : Index (n+1))
    (h : j ≠ i.castSucc) : face (flip i σ) j = face σ j := by
  have fix (k : Index (n+1)) (hk : k ≤ j) : swap i.castSucc i.succ k ≤ j := by
    rw [swap_apply_def]
    split_ifs with e e
    · subst k
      have hh := lt_of_le_of_ne hk (Ne.symm h)
      exact (show i.val+1 ≤ j.val from hh)
    · subst k
      exact le_trans (le_of_lt Fin.castSucc_lt_succ) hk
    · exact hk
  ext x
  simp only [face,mem_image,mem_Iic,flip,Perm.mul_apply]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨_,fix k hk,rfl⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨_,fix k hk,by simp⟩

abbrev edge (i : Index (n+1)) (x : Δ n) : Δ (n+1) :=
  stdSimplex.map i.succAbove x

lemma edge_zero (i : Index (n+1)) (x : Δ n) : edge i x i = 0 := by
  simp [edge,stdSimplex.map_coe,FunOnFinite.linearMap_apply_apply,Fin.succAbove_ne]

lemma flip_edge (i : Index n) (σ : Order (n+1)) :
    (fun x : Δ n => affine (center (flip i σ)) (edge i.castSucc x)) =
    (fun x : Δ n => affine (center σ) (edge i.castSucc x)) := by
  funext x
  apply Subtype.ext
  funext k
  change avg (edge i.castSucc x) _ = avg (edge i.castSucc x) _
  apply sum_congr rfl
  intro j _
  by_cases h : j = i.castSucc
  · subst j
    simp [edge_zero]
  · have e : center (flip i σ) j = center σ j := by
      apply Subtype.ext
      simp only [center,flip_face i σ j h]
    simp only [e]

variable {A : Type} [AddCommGroup A]

theorem internal (i : Index n) (F : (Δ n → Δ (n+1)) → A) :
    ∑ σ : Order (n+1), sign σ • F (fun x => affine (center σ) (edge i.castSucc x)) = 0 := by
  apply sum_involution (fun σ _ => flip i σ)
  · intro σ _
    rw [flip_edge]
    have e : sign (flip i σ) = -sign σ := by
      simp [sign,flip,Perm.sign_swap (diff i)]
    rw [e,neg_smul,add_neg_cancel]
  · intro σ _ _ h
    apply diff i
    apply σ.injective
    exact (show flip i σ i.castSucc = σ i.castSucc from
      congrArg (fun f : Order (n+1) => f i.castSucc) h).symm.trans (by simp [flip])
  · exact fun _ _ => mem_univ _
  · intro σ _
    simp [flip,mul_assoc]

def extend (i : Index (n+1)) (τ : Order n) : Order (n+1) :=
  i.cycleRange⁻¹ * Perm.decomposeFin.symm (0,τ) * (Fin.last (n+1)).cycleRange

lemma extend_last (i : Index (n+1)) (τ : Order n) : extend i τ (Fin.last (n+1)) = i := by
  simp only [extend,Perm.mul_apply,Fin.cycleRange_self,Perm.decomposeFin_symm_apply_zero]
  exact i.cycleRange.symm_apply_eq.mpr (Fin.cycleRange_self i).symm

lemma extend_cast (i : Index (n+1)) (τ : Order n) (j : Index n) :
    extend i τ j.castSucc = i.succAbove (τ j) := by
  have e : (Fin.last (n+1)).cycleRange j.castSucc = j.succ := by
    simpa only [Fin.succAbove_last] using Fin.cycleRange_succAbove (Fin.last (n+1)) j
  simp only [extend,Perm.mul_apply,e,Perm.decomposeFin_symm_apply_succ,swap_self]
  exact Fin.cycleRange_symm_succ i _

lemma extend_sign (i : Index (n+1)) (τ : Order n) :
    sign (extend i τ) * (-1)^(n+1) = (-1)^i.val * sign τ := by
  have val (k : ℕ) : (((-1 : ℤˣ)^k : ℤˣ) : ℤ) = (-1)^k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ,Units.val_mul,ih,pow_succ]; rfl
  have h : (-1 : ℤ)^(n+1) * (-1)^(n+1) = 1 := by
    rw [← mul_pow]; simp
  simp only [sign,extend,Perm.sign_mul,Perm.sign_inv,Perm.decomposeFin.symm_sign,
    if_true,one_mul,Fin.sign_cycleRange,Fin.val_last,Units.val_mul,val,
    mul_assoc,h,mul_one]

def flags : Index (n+1) × Order n ≃ Order (n+1) :=
  Equiv.ofBijective (fun p => extend p.1 p.2) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · rintro ⟨i,σ⟩ ⟨j,τ⟩ (h : extend i σ = extend j τ)
      have e := congrArg (fun f : Order (n+1) => f (Fin.last (n+1))) h
      simp only [extend_last] at e
      subst j
      have eq : σ = τ := by
        apply Equiv.ext
        intro k
        apply (Fin.succAbove_right_injective (p := i))
        rw [← extend_cast,← extend_cast,h]
      rw [eq]
    · exact (Fintype.card_congr Perm.decomposeFin).symm)

lemma edge_apply (i : Index (n+1)) (x : Δ n) (j : Index n) :
    edge i x (i.succAbove j) = x j := by
  simp [edge,stdSimplex.map_coe,FunOnFinite.linearMap_apply_apply,
    Fin.succAbove_right_injective.eq_iff,sum_filter]

lemma extend_face (i : Index (n+1)) (τ : Order n) (j : Index n) :
    face (extend i τ) j.castSucc = (face τ j).image i.succAbove := by
  rw [face,← Fin.finsetImage_castSucc_Iic,image_image,face,image_image]
  exact image_congr fun k _ => extend_cast i τ k

lemma center_apply (σ : Order n) (j k : Index n) :
    center σ j k = if k ∈ face σ j then ((face σ j).card : ℝ)⁻¹ else 0 := rfl

lemma extend_center (i : Index (n+1)) (τ : Order n) (j : Index n) :
    center (extend i τ) j.castSucc = edge i (center τ j) := by
  apply Subtype.ext
  funext k
  change center (extend i τ) j.castSucc k = edge i (center τ j) k
  refine Fin.succAboveCases i ?_ (fun k => ?_) k
  · rw [edge_zero]
    simp [center_apply,extend_face,mem_image,Fin.succAbove_ne]
  · rw [edge_apply]
    simp [center_apply,extend_face,card_image_of_injective _ Fin.succAbove_right_injective,
      mem_image,Fin.succAbove_right_injective.eq_iff]

lemma exterior (i : Index (n+1)) (τ : Order n) :
    (fun x : Δ n => affine (center (extend i τ)) (edge (Fin.last (n+1)) x)) =
    (fun x : Δ n => edge i (affine (center τ) x)) := by
  funext x
  apply Subtype.ext
  funext k
  change (∑ j : Fin (n+1+1), edge (Fin.last (n+1)) x j * center (extend i τ) j k) = edge i (affine (center τ) x) k
  rw [Fin.sum_univ_castSucc,edge_zero,zero_mul,add_zero]
  have e (j : Index n) : edge (Fin.last (n+1)) x j.castSucc = x j := by
    simpa only [Fin.succAbove_last] using edge_apply (Fin.last (n+1)) x j
  simp_rw [e,extend_center]
  refine Fin.succAboveCases i ?_ (fun j => ?_) k
  · simp [edge_zero]
  · simp only [edge_apply]
    rfl

/-- Boundary of the signed subdivision equals subdivision of the boundary. -/
theorem signed_boundary (F : (Δ n → Δ (n+1)) → A) :
    (∑ σ : Order (n+1), sign σ • ∑ i : Index (n+1), (-1 : ℤ)^i.val •
      F (fun x => affine (center σ) (edge i x))) =
    ∑ i : Index (n+1), (-1 : ℤ)^i.val • ∑ τ : Order n, sign τ •
      F (fun x => edge i (affine (center τ) x)) := by
  simp_rw [Finset.smul_sum]
  rw [sum_comm,Fin.sum_univ_castSucc]
  have vanish (i : Index n) :
      ∑ σ : Order (n+1), sign σ • (-1 : ℤ)^i.castSucc.val •
        F (fun x => affine (center σ) (edge i.castSucc x)) = 0 := by
    simp_rw [smul_comm (sign _) ((-1 : ℤ)^_),← Finset.smul_sum,internal i F,smul_zero]
  rw [sum_eq_zero (fun i _ => vanish i),zero_add,← Equiv.sum_comp flags,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro τ _
  change sign (extend i τ) • (-1 : ℤ)^(n+1) •
    F (fun x => affine (center (extend i τ)) (edge (Fin.last (n+1)) x)) = _
  rw [exterior,smul_smul,extend_sign,smul_smul]

open MV CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {X : Type} [TopologicalSpace X] {S T : Set X}

def side (x : simplex S (n+1)) (i : Index (n+1)) : simplex S n :=
  (TopCat.toSSet.obj (TopCat.of S)).δ i x

lemma edge_weights (i : Index (n+1)) (p : Δ n) :
    Convexity.StdSimplex.map i.succAbove ((weightsHomeo n).symm p) =
      (weightsHomeo (n+1)).symm (edge i p) := by
  apply (weightsHomeo (n+1)).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  funext k
  change (Finsupp.mapDomain i.succAbove (Finsupp.equivFunOnFinite.symm p.val)) k =
    edge i p k
  refine Fin.succAboveCases i ?_ (fun j => ?_) k
  · rw [edge_zero]
    exact Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨j,h⟩
      exact i.succAbove_ne j h)
  · rw [Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective,edge_apply]
    simp; rfl

lemma side_apply (x : simplex S (n+1)) (i : Index (n+1)) (p : Δ n) :
    simplexEquiv S n (side x i) p = simplexEquiv S (n+1) x (edge i p) := by
  exact congrArg (TopCat.toSSetObjEquiv (TopCat.of S)
    (Opposite.op (SimplexCategory.mk (n+1))) x) (edge_weights i p)

lemma gen_d (x : simplex S (n+1)) :
    gen x ≫ (C S).d (n+1) n =
      ∑ i : Index (n+1), (-1 : ℤ)^i.val • gen (side x i) :=
  SSet.ιChainComplex_d _ Z x

def sd (S : Set X) (n : ℕ) : (C S).X n ⟶ (C S).X n :=
  Sigma.desc (fun x : simplex S n => ∑ σ : Order n, sign σ • gen (restrict x [σ]))

lemma gen_sd (x : simplex S n) :
    gen x ≫ sd S n = ∑ σ : Order n, sign σ • gen (restrict x [σ]) :=
  Sigma.ι_comp_desc _ _

lemma restrict_apply (x : simplex S n) (σ : Order n) (p : Δ n) :
    simplexEquiv S n (restrict x [σ]) p = simplexEquiv S n x (affine (center σ) p) := by
  rw [restrict,Equiv.apply_symm_apply]
  rfl

lemma sd_comm (S : Set X) (n : ℕ) :
    sd S (n+1) ≫ (C S).d (n+1) n = (C S).d (n+1) n ≫ sd S n := by
  apply Sigma.hom_ext
  intro x
  change gen x ≫ _ = gen x ≫ _
  rw [← Category.assoc,gen_sd,← Category.assoc,gen_d]
  simp only [Preadditive.sum_comp,Preadditive.zsmul_comp,gen_sd,gen_d]
  let f : ContinuousMap (Δ n) (Δ (n+1)) → (Δ n → Δ (n+1)) := fun g => g
  let G := fun g : ContinuousMap (Δ n) (Δ (n+1)) =>
    gen ((simplexEquiv S n).symm ((simplexEquiv S (n+1) x).comp g))
  let F := Function.extend f G (fun _ => 0)
  have hf : Function.Injective f := fun _ _ h => ContinuousMap.ext (congrFun h)
  have use (g : ContinuousMap (Δ n) (Δ (n+1))) (y : simplex S n)
      (e : ∀ p, simplexEquiv S n y p = simplexEquiv S (n+1) x (g p)) :
      F g = gen y := by
    change Function.extend f G _ (f g) = _
    rw [hf.extend_apply]
    apply congrArg gen
    exact (Equiv.symm_apply_eq _).mpr (ContinuousMap.ext fun p => (e p).symm)
  let d (i : Index (n+1)) : ContinuousMap (Δ n) (Δ (n+1)) :=
    ⟨edge i,stdSimplex.continuous_map _⟩
  have a (σ : Order (n+1)) (i : Index (n+1)) :
      F (fun p => affine (center σ) (edge i p)) = gen (side (restrict x [σ]) i) :=
    use ((affine (center σ)).comp (d i)) _ fun p => by rw [side_apply,restrict_apply]; rfl
  have b (i : Index (n+1)) (τ : Order n) :
      F (fun p => edge i (affine (center τ) p)) = gen (restrict (side x i) [τ]) :=
    use ((d i).comp (affine (center τ))) _ fun p => by rw [restrict_apply,side_apply]; rfl
  simpa only [a,b] using signed_boundary F

def subdivision (S : Set X) : C S ⟶ C S where
  f := sd S
  comm' := by
    intro i j h
    change j + 1 = i at h
    subst i
    exact sd_comm S j

lemma push_restrict (h : S ⊆ T) (x : simplex S n) (σ : Order n) :
    push h n (restrict x [σ]) = restrict (push h n x) [σ] := by
  apply (simplexEquiv T n).injective
  apply ContinuousMap.ext
  intro p
  rw [push_val,restrict_apply,restrict_apply,push_val]

@[reassoc]
lemma natural (h : S ⊆ T) : incl h ≫ subdivision T = subdivision S ≫ incl h := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [comp_f,comp_f]
  apply Sigma.hom_ext
  intro x
  change gen x ≫ (incl h).f n ≫ sd T n = gen x ≫ sd S n ≫ (incl h).f n
  rw [← Category.assoc,gen_incl,gen_sd,← Category.assoc,gen_sd]
  simp only [Preadditive.sum_comp,Preadditive.zsmul_comp,gen_incl,push_restrict]

lemma preserves (S T : Set X) :
    MV.compare S T ≫ subdivision (S ∪ T) ≫ quotientMap S T = 0 := by
  apply (cancel_epi (MV.π S T)).mp
  rw [compare_π_assoc,comp_zero]
  have h : sumMap S T ≫ quotientMap S T = 0 := by
    rw [← compare_π,Category.assoc,quotientMap,cokernel.condition,comp_zero]
  have l := congrArg (fun f => biprod.inl ≫ f) h
  have r := congrArg (fun f => biprod.inr ≫ f) h
  simp only [sumMap,biprod.inl_desc_assoc,biprod.inr_desc_assoc,comp_zero] at l r
  apply biprod.hom_ext'
  · rw [sumMap,biprod.inl_desc_assoc,natural_assoc,l,comp_zero,comp_zero]
  · rw [sumMap,biprod.inr_desc_assoc,natural_assoc,r,comp_zero,comp_zero]

def relativeSd (S T : Set X) : relative S T ⟶ relative S T :=
  cokernel.desc _ _ (preserves S T)

lemma descends (S T : Set X) :
    quotientMap S T ≫ relativeSd S T = subdivision (S ∪ T) ≫ quotientMap S T :=
  cokernel.π_desc _ _ _

theorem formula (S T : Set X) (n : ℕ) : Formula S T (relativeSd S T) n := by
  intro x
  refine ⟨sign,?_⟩
  rw [term,Category.assoc,← comp_f,descends,comp_f,← Category.assoc]
  change (gen x ≫ sd (S ∪ T) n) ≫ _ = _
  rw [gen_sd]
  simp only [Preadditive.sum_comp,Preadditive.zsmul_comp,term]

open Geometry in
theorem finite_of_homotopy (F : Equation)
    (h : ∀ S T : Set (Solid F), IsOpen S → IsOpen T →
      Nonempty (Homotopy (relativeSd S T) (𝟙 _))) :
    Module.Finite ℤ (middle F) := by
  apply finite_of_step
  intro S T hs ht
  exact ⟨relativeSd S T,h S T hs ht,fun k _ _ => formula S T k⟩

end
end PeriodFibres.Quartic.Homology.Subdivision
