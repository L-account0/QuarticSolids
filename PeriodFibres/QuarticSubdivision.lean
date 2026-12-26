module

public import PeriodFibres.QuarticMayerVietoris

@[expose] public section

namespace PeriodFibres.Quartic.Homology.Subdivision
noncomputable section
open Filter Finset
variable {n : ℕ}

abbrev Index (n : ℕ) := Fin (n+1)
abbrev Δ (n : ℕ) := ↥(stdSimplex ℝ (Index n))
abbrev Order (n : ℕ) := Equiv.Perm (Index n)

def weight (n : ℕ) : ℝ := (↑n + 1 : ℝ)⁻¹

lemma weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity
lemma weight_le (n : ℕ) : weight n ≤ 1 := by
  unfold weight
  exact inv_le_one_of_one_le₀ (by simp)

/-- The face spanned by the first j+1 vertices in this order. -/
def face (σ : Order n) (j : Index n) : Finset (Index n) :=
  (Iic j).image σ

lemma first_mem (σ : Order n) (j : Index n) : σ 0 ∈ face σ j :=
  mem_image.mpr ⟨0,mem_Iic.mpr (Fin.zero_le _),rfl⟩

def center (σ : Order n) (j : Index n) : Δ n :=
  ⟨fun k => if k ∈ face σ j then ((face σ j).card : ℝ)⁻¹ else 0, by
    constructor
    · intro k
      dsimp only
      split <;> positivity
    · have hp : (0 : ℝ) < (face σ j).card := by
        exact_mod_cast card_pos.mpr ⟨_,first_mem σ j⟩
      rw [← sum_filter]
      simp [hp.ne']⟩

lemma common (σ : Order n) (j : Index n) : weight n ≤ center σ j (σ 0) := by
  change weight n ≤ if σ 0 ∈ face σ j then ((face σ j).card : ℝ)⁻¹ else 0
  rw [if_pos (first_mem σ j)]

  unfold weight
  apply inv_anti₀
  · exact_mod_cast card_pos.mpr ⟨_,first_mem σ j⟩
  exact_mod_cast (show (face σ j).card ≤ n+1 by simpa [Index] using card_le_univ (face σ j))

def avg (x : Δ n) (v : Index n → ℝ) := ∑ i, x i * v i

def affine (b : Index n → Δ n) : ContinuousMap (Δ n) (Δ n) where
  toFun x := ⟨fun k => avg x (fun i => b i k), by
    constructor
    · intro k
      exact sum_nonneg fun i _ => mul_nonneg (stdSimplex.zero_le x i) (stdSimplex.zero_le (b i) k)
    · unfold avg
      rw [sum_comm]
      simp_rw [← mul_sum,stdSimplex.sum_eq_one,mul_one]
      exact stdSimplex.sum_eq_one x⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtypeVal).mul continuous_const

lemma avg_affine (b : Index n → Δ n) (x : Δ n) (v : Index n → ℝ) :
    avg (affine b x) v = avg x (fun i => avg (b i) v) := by
  change ∑ k, (∑ i, x i * b i k) * v k = ∑ i, x i * ∑ k, b i k * v k
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [mul_sum]

lemma squeeze (x : Δ n) (v : Index n → ℝ) {l u : ℝ}
    (h : ∀ i, l ≤ v i ∧ v i ≤ u) (k : Index n) :
    l + x k * (v k - l) ≤ avg x v ∧ avg x v ≤ u - x k * (u - v k) := by
  have lo : x k * (v k - l) ≤ ∑ i, x i * (v i - l) :=
    single_le_sum (f := fun i => x i * (v i - l))
      (fun i _ => mul_nonneg (stdSimplex.zero_le x i) (sub_nonneg.mpr (h i).1)) (mem_univ k)
  have hi : x k * (u - v k) ≤ ∑ i, x i * (u - v i) :=
    single_le_sum (f := fun i => x i * (u - v i))
      (fun i _ => mul_nonneg (stdSimplex.zero_le x i) (sub_nonneg.mpr (h i).2)) (mem_univ k)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,stdSimplex.sum_eq_one,one_mul] at lo hi
  unfold avg
  constructor <;> linarith

def piece : List (Order n) → ContinuousMap (Δ n) (Δ n)
  | [] => ContinuousMap.id _
  | σ :: t => (affine (center σ)).comp (piece t)

lemma oscillation (t : List (Order n)) (x y : Δ n) (v : Index n → ℝ) {l u : ℝ}
    (h : ∀ i, l ≤ v i ∧ v i ≤ u) :
    avg (piece t x) v - avg (piece t y) v ≤ (u-l) * (1-weight n)^t.length := by
  induction t generalizing v l u with
  | nil =>
    have hx : avg x v ≤ u := by
      have H := (squeeze x v h 0).2
      exact H.trans (sub_le_self _ (mul_nonneg (stdSimplex.zero_le x _) (sub_nonneg.mpr (h 0).2)))
    have hy : l ≤ avg y v :=
      le_trans (le_add_of_nonneg_right (mul_nonneg (stdSimplex.zero_le y 0)
        (sub_nonneg.mpr (h 0).1))) (squeeze y v h 0).1
    simpa [piece] using sub_le_sub hx hy
  | cons σ t ih =>
    simp only [piece,ContinuousMap.comp_apply,avg_affine,List.length_cons]
    let k := σ 0
    have bound (i : Index n) :
        l + weight n * (v k - l) ≤ avg (center σ i) v ∧
        avg (center σ i) v ≤ u - weight n * (u - v k) := by
      obtain ⟨a,b⟩ := squeeze (center σ i) v h k
      exact ⟨le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (common σ i) (sub_nonneg.mpr (h k).1))) a,
        b.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
          (common σ i) (sub_nonneg.mpr (h k).2)) _)⟩
    apply (ih _ bound).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

lemma coordinate (t : List (Order n)) (x y : Δ n) (k : Index n) :
    piece t x k - piece t y k ≤ (1-weight n)^t.length := by
  have h := oscillation t x y (fun i => if i = k then (1 : ℝ) else 0)
    (l := 0) (u := 1) (by intro i; split <;> simp)
  simpa [avg] using h

theorem contraction (t : List (Order n)) (x y : Δ n) :
    dist (piece t x) (piece t y) ≤ (1-weight n)^t.length := by
  change dist (piece t x).val (piece t y).val ≤ _
  apply (dist_pi_le_iff (pow_nonneg (sub_nonneg.mpr (weight_le n)) _)).mpr
  intro k
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨coordinate t x y k,coordinate t y x k⟩

theorem mesh (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ t : List (Order n), t.length = m →
      ∃ p : Δ n, ∀ q, dist (piece t q) p < δ := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (weight_le n))
    (sub_lt_self (1 : ℝ) (weight_pos n))
  filter_upwards [h.eventually (gt_mem_nhds hd)] with m hm
  intro t ht
  refine ⟨piece t (stdSimplex.vertex 0),fun q => (contraction t q _).trans_lt ?_⟩
  rw [ht]
  exact hm

open MV CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {X : Type} [TopologicalSpace X] {S T : Set X}

def restrict (x : simplex S n) (t : List (Order n)) : simplex S n :=
  (simplexEquiv S n).symm ((simplexEquiv S n x).comp (piece t))

lemma append (x : simplex S n) (t : List (Order n)) (σ : Order n) :
    restrict (restrict x t) [σ] = restrict x (t ++ [σ]) := by
  have e : piece (t ++ [σ]) = (piece t).comp (piece [σ]) := by
    induction t with
    | nil => rfl
    | cons a t ih =>
      rw [List.cons_append,piece,ih]
      rfl
  unfold restrict
  rw [Equiv.apply_symm_apply,e]
  rfl

def repeatMap {Q : Ch} (f : Q ⟶ Q) : ℕ → (Q ⟶ Q)
  | 0 => 𝟙 Q
  | m+1 => f ≫ repeatMap f m

lemma repeat_id {Q : Ch} {f : Q ⟶ Q} (h : Homotopy f (𝟙 Q)) (m : ℕ) :
    Nonempty (Homotopy (repeatMap f m) (𝟙 Q)) := by
  induction m with
  | zero => exact ⟨Homotopy.refl _⟩
  | succ m ih => exact ⟨(h.compRightId _).trans ih.some⟩

abbrev term (S T : Set X) (x : simplex (S ∪ T) n) :=
  gen x ≫ (quotientMap S T).f n

def Formula (S T : Set X) (f : relative S T ⟶ relative S T) (n : ℕ) : Prop :=
  ∀ x : simplex (S ∪ T) n, ∃ a : Order n → ℤ,
    term S T x ≫ f.f n = ∑ σ, a σ • term S T (restrict x [σ])

theorem shrinks (hs : IsOpen S) (ht : IsOpen T)
    {f : relative S T ⟶ relative S T} (h : Homotopy f (𝟙 _)) (step : Formula S T f n) :
    Shrinks (relative S T) n := by
  apply shrinks_of_generators S T n (repeatMap f) (repeat_id h)
  intro x
  obtain ⟨δ,hd,H⟩ := small_restriction hs ht x
  filter_upwards [mesh n hd] with N hN
  have kill (m : ℕ) (t : List (Order n)) (len : t.length + m = N) :
      term S T (restrict x t) ≫ (repeatMap f m).f n = 0 := by
    induction m generalizing t with
    | zero =>
      obtain ⟨p,hp⟩ := hN t len
      rw [repeatMap,id_f,Category.comp_id]
      exact H p (piece t) hp
    | succ m ih =>
      obtain ⟨a,ha⟩ := step (restrict x t)
      rw [repeatMap,comp_f,← Category.assoc,ha,Preadditive.sum_comp]
      apply sum_eq_zero
      intro σ _
      rw [Preadditive.zsmul_comp,append,ih _ (by simp; omega),smul_zero]
  have k := kill N [] (Nat.zero_add N)
  have e : restrict x [] = x := by
    unfold restrict
    exact (simplexEquiv (S ∪ T) n).symm_apply_apply x
  rw [e,term,Category.assoc] at k
  exact k

open Geometry in
theorem finite_of_step (F : Equation)
    (subdivide : ∀ S T : Set (Solid F), IsOpen S → IsOpen T →
      ∃ f : relative S T ⟶ relative S T, Nonempty (Homotopy f (𝟙 _)) ∧
        ∀ k, 1 ≤ k → k ≤ 4 → Formula S T f k) :
    Module.Finite ℤ (middle F) := by
  apply finite_of_subdivision
  intro S T hs ht k hk hk'
  obtain ⟨f,⟨h⟩,step⟩ := subdivide S T hs ht
  exact shrinks hs ht h (step k hk hk')

end
end PeriodFibres.Quartic.Homology.Subdivision
