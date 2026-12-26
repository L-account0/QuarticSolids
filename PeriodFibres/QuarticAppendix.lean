module

public import PeriodFibres.QuarticWitness

@[expose] public section
namespace PeriodFibres.Quartic.IVHS
open Matrix
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Split exactness in coordinates, including the chosen kernel basis. -/
def Split {a b d : ℕ} (K : Mat b a) (P : Mat d b) (R : Mat a b) (S : Mat b d) : Prop :=
  P * K = 0 ∧ R * K = 1 ∧ P * S = 1 ∧ K * R + S * P = 1


def splitCheck {a b d : ℕ} (K : Sparse b a) (P : Sparse d b)
    (R : Sparse a b) (S : Sparse b d) : Bool :=
  same (mul P K) (zeroM d a) && same (mul R K) (ident a) &&
  same (mul P S) (ident d) &&
  same (plus (mul K R) (mul S P)) (ident b) &&
  (mul K R).den != 0 && (mul S P).den != 0

lemma split_sound {a b d : ℕ} (K : Sparse b a) (P : Sparse d b)
    (R : Sparse a b) (S : Sparse b d) (h : splitCheck K P R S = true) :
    Split K.mat P.mat R.mat S.mat := by
  simp only [splitCheck,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  have e := same_eq _ _ h₄
  rw [plus_mat _ _ h₅ h₆,mul_mat,mul_mat,ident_mat] at e
  exact ⟨by simpa only [mul_mat,zero_mat] using same_eq _ _ h₁,
    by simpa only [mul_mat,ident_mat] using same_eq _ _ h₂,
    by simpa only [mul_mat,ident_mat] using same_eq _ _ h₃,e⟩

theorem Split.kernel_iff {a b d : ℕ} {K : Mat b a} {P : Mat d b} {R : Mat a b} {S : Mat b d}
    (h : Split K P R S) (x : Fin b → ℚ) :
    P.mulVec x = 0 ↔ ∃! y, K.mulVec y = x := by
  obtain ⟨pk,rk,_,total⟩ := h
  constructor
  · intro hx
    refine ⟨R.mulVec x,?_,?_⟩
    · have e := congrArg (fun A : Mat b b => A.mulVec x) total
      simpa only [add_mulVec,← mulVec_mulVec,hx,mulVec_zero,add_zero,one_mulVec] using e
    · intro y hy
      rw [← hy,mulVec_mulVec,rk,one_mulVec]
  · rintro ⟨y,rfl,_⟩
    rw [mulVec_mulVec,pk,zero_mulVec]



lemma project_eq (c : ℤ) : (project c).mat = (quotient c).mat * multiply.mat :=
  mul_mat _ _

lemma frames_eq (c : ℤ) (k : ℕ) : (frames c k).mat =
    (quotient c).mat * multiply.mat * (action k).mat * (kernel c).mat := by
  simp only [frames,mul_mat,project_eq,Matrix.mul_assoc]

lemma variations_eq (c : ℤ) (k : ℕ) : (variations c k).mat =
    (quotient c).mat * (⟨deriv (quart k),1⟩ : Sparse 35 16).mat :=
  mul_mat _ _

lemma nullity (c : ℤ) (d : ℕ) (h : (differential c).mat.rank = d) :
    Module.finrank ℚ (LinearMap.ker (differential c).mat.mulVecLin) = 135 - d := by
  have e := LinearMap.finrank_range_add_finrank_ker (differential c).mat.mulVecLin
  rw [Matrix.finrank_range_mulVecLin,h] at e
  simp at e
  omega

theorem dimensions :
    (words 2).length = 10 ∧ (words 4).length = 35 ∧ pairs.length = 55 ∧
    rest.length = 20 ∧ free.length = 19 := by decide +kernel


theorem multiplication_split : Split relations.mat multiply.mat selectI.mat lift.mat :=
  split_sound relations multiply selectI lift (by decide +kernel)

def Coordinates (c : ℤ) : Prop :=
  Split (jac c).mat (quotient c).mat selectJ.mat sectionQ.mat ∧
  Split (kernel c).mat (project c).mat selectK.mat (lift.mat * sectionQ.mat)

def coordinatesCheck (c : ℤ) :=
  splitCheck (jac c) (quotient c) selectJ sectionQ &&
  splitCheck (kernel c) (project c) selectK (mul lift sectionQ)

lemma coordinates_sound (c : ℤ) (h : coordinatesCheck c = true) : Coordinates c := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  have e := split_sound _ _ _ _ b
  rw [mul_mat] at e
  exact ⟨split_sound _ _ _ _ a,e⟩

theorem fermat_coordinates : Coordinates 0 := coordinates_sound 0 (by decide +kernel)
theorem mixed_coordinates : Coordinates 1 := coordinates_sound 1 (by decide +kernel)

def Ranks (c : ℤ) (u d : ℕ) : Prop :=
  (fixedBlock c).mat.rank = 84 ∧ (formBlock c).mat.rank = u ∧
  (differential c).mat.rank = d


/-- Check the left inverse and spanning identities in bounded intervals.
Each interval is a separate kernel reduction to bound peak memory. -/
def entryTest {m n : ℕ} (A B : Sparse m n) (j : ℕ) : Bool :=
  vanishes (scale B.den (A.col j) ++ scale (-(A.den : ℤ)) (B.col j))

variable {m n r : ℕ}
def slice (A : Sparse m n) (w : Witness m n r) (start len : ℕ) : Bool :=
  let B := mul A w.select
  (List.range len).all fun i =>
    let j := start+i
    (if j < r then entryTest (mul w.left B) (ident r) j else true) &&
    (if j < n then entryTest (mul B w.coords) A j else true)

def Covered (A : Sparse m n) (w : Witness m n r) (stop : ℕ) : Prop :=
  ∀ j < stop, (j < r → entryTest (mul w.left (mul A w.select)) (ident r) j = true) ∧
    (j < n → entryTest (mul (mul A w.select) w.coords) A j = true)

lemma extendCoverage {A : Sparse m n} {w : Witness m n r} {start len : ℕ}
    (h : Covered A w start) (e : slice A w start len = true) :
    Covered A w (start+len) := by
  intro j hj
  by_cases lt : j < start
  · exact h j lt
  simp only [slice,List.all_eq_true,List.mem_range,Bool.and_eq_true] at e
  have a := e (j-start) (by omega)
  rw [Nat.add_sub_of_le (by omega : start ≤ j)] at a
  exact ⟨fun hr => by simpa only [if_pos hr] using a.1,
         fun hn => by simpa only [if_pos hn] using a.2⟩

lemma checkedCoverage {A : Sparse m n} {w : Witness m n r}
    (hr : r ≤ n) (h : Covered A w n)
    (d : A.den ≠ 0 ∧ w.select.den ≠ 0 ∧ w.left.den ≠ 0 ∧ w.coords.den ≠ 0) :
    A.mat.rank = r := by
  apply rank_checked A w
  simp only [verify,same,List.all_eq_true,List.mem_range,Bool.and_eq_true,bne_iff_ne]
  obtain ⟨da,ds,dl,dc⟩ := d
  refine ⟨⟨⟨?_,?_⟩,fun j hj => (h j (hj.trans_le hr)).1 hj⟩,
    ⟨⟨?_,da⟩,fun j hj => (h j hj).2 hj⟩⟩ <;> simp [mul,ident,da,ds,dl,dc]

private theorem form0_0 : Covered (formBlock 0) form0 0 := by
  intro j h
  omega
private theorem form0_12 : Covered (formBlock 0) form0 12 :=
  extendCoverage (len := 12) form0_0 (by decide +kernel)
private theorem form0_24 : Covered (formBlock 0) form0 24 :=
  extendCoverage (len := 12) form0_12 (by decide +kernel)
private theorem form0_35 : Covered (formBlock 0) form0 35 :=
  extendCoverage (len := 11) form0_24 (by decide +kernel)
theorem form0_rank : (formBlock 0).mat.rank = 31 :=
  checkedCoverage (by decide) form0_35 (by decide +kernel)

private theorem fixed0_0 : Covered (fixedBlock 0) fixed0 0 := by
  intro j h
  omega
private theorem fixed0_12 : Covered (fixedBlock 0) fixed0 12 :=
  extendCoverage (len := 12) fixed0_0 (by decide +kernel)
private theorem fixed0_24 : Covered (fixedBlock 0) fixed0 24 :=
  extendCoverage (len := 12) fixed0_12 (by decide +kernel)
private theorem fixed0_36 : Covered (fixedBlock 0) fixed0 36 :=
  extendCoverage (len := 12) fixed0_24 (by decide +kernel)
private theorem fixed0_48 : Covered (fixedBlock 0) fixed0 48 :=
  extendCoverage (len := 12) fixed0_36 (by decide +kernel)
private theorem fixed0_60 : Covered (fixedBlock 0) fixed0 60 :=
  extendCoverage (len := 12) fixed0_48 (by decide +kernel)
private theorem fixed0_72 : Covered (fixedBlock 0) fixed0 72 :=
  extendCoverage (len := 12) fixed0_60 (by decide +kernel)
private theorem fixed0_84 : Covered (fixedBlock 0) fixed0 84 :=
  extendCoverage (len := 12) fixed0_72 (by decide +kernel)
private theorem fixed0_96 : Covered (fixedBlock 0) fixed0 96 :=
  extendCoverage (len := 12) fixed0_84 (by decide +kernel)
private theorem fixed0_100 : Covered (fixedBlock 0) fixed0 100 :=
  extendCoverage (len := 4) fixed0_96 (by decide +kernel)
theorem fixed0_rank : (fixedBlock 0).mat.rank = 84 :=
  checkedCoverage (by decide) fixed0_100 (by decide +kernel)

private theorem full0_0 : Covered (differential 0) full0 0 := by
  intro j h
  omega
private theorem full0_12 : Covered (differential 0) full0 12 :=
  extendCoverage (len := 12) full0_0 (by decide +kernel)
private theorem full0_24 : Covered (differential 0) full0 24 :=
  extendCoverage (len := 12) full0_12 (by decide +kernel)
private theorem full0_36 : Covered (differential 0) full0 36 :=
  extendCoverage (len := 12) full0_24 (by decide +kernel)
private theorem full0_48 : Covered (differential 0) full0 48 :=
  extendCoverage (len := 12) full0_36 (by decide +kernel)
private theorem full0_60 : Covered (differential 0) full0 60 :=
  extendCoverage (len := 12) full0_48 (by decide +kernel)
private theorem full0_72 : Covered (differential 0) full0 72 :=
  extendCoverage (len := 12) full0_60 (by decide +kernel)
private theorem full0_84 : Covered (differential 0) full0 84 :=
  extendCoverage (len := 12) full0_72 (by decide +kernel)
private theorem full0_96 : Covered (differential 0) full0 96 :=
  extendCoverage (len := 12) full0_84 (by decide +kernel)
private theorem full0_108 : Covered (differential 0) full0 108 :=
  extendCoverage (len := 12) full0_96 (by decide +kernel)
private theorem full0_120 : Covered (differential 0) full0 120 :=
  extendCoverage (len := 12) full0_108 (by decide +kernel)
private theorem full0_132 : Covered (differential 0) full0 132 :=
  extendCoverage (len := 12) full0_120 (by decide +kernel)
private theorem full0_135 : Covered (differential 0) full0 135 :=
  extendCoverage (len := 3) full0_132 (by decide +kernel)
theorem full0_rank : (differential 0).mat.rank = 115 :=
  checkedCoverage (by decide) full0_135 (by decide +kernel)

private theorem form1_0 : Covered (formBlock 1) form1 0 := by
  intro j h
  omega
private theorem form1_12 : Covered (formBlock 1) form1 12 :=
  extendCoverage (len := 12) form1_0 (by decide +kernel)
private theorem form1_24 : Covered (formBlock 1) form1 24 :=
  extendCoverage (len := 12) form1_12 (by decide +kernel)
private theorem form1_35 : Covered (formBlock 1) form1 35 :=
  extendCoverage (len := 11) form1_24 (by decide +kernel)
theorem form1_rank : (formBlock 1).mat.rank = 34 :=
  checkedCoverage (by decide) form1_35 (by decide +kernel)

private theorem fixed1_0 : Covered (fixedBlock 1) fixed1 0 := by
  intro j h
  omega
private theorem fixed1_12 : Covered (fixedBlock 1) fixed1 12 :=
  extendCoverage (len := 12) fixed1_0 (by decide +kernel)
private theorem fixed1_24 : Covered (fixedBlock 1) fixed1 24 :=
  extendCoverage (len := 12) fixed1_12 (by decide +kernel)
private theorem fixed1_36 : Covered (fixedBlock 1) fixed1 36 :=
  extendCoverage (len := 12) fixed1_24 (by decide +kernel)
private theorem fixed1_48 : Covered (fixedBlock 1) fixed1 48 :=
  extendCoverage (len := 12) fixed1_36 (by decide +kernel)
private theorem fixed1_60 : Covered (fixedBlock 1) fixed1 60 :=
  extendCoverage (len := 12) fixed1_48 (by decide +kernel)
private theorem fixed1_72 : Covered (fixedBlock 1) fixed1 72 :=
  extendCoverage (len := 12) fixed1_60 (by decide +kernel)
private theorem fixed1_84 : Covered (fixedBlock 1) fixed1 84 :=
  extendCoverage (len := 12) fixed1_72 (by decide +kernel)
private theorem fixed1_96 : Covered (fixedBlock 1) fixed1 96 :=
  extendCoverage (len := 12) fixed1_84 (by decide +kernel)
private theorem fixed1_100 : Covered (fixedBlock 1) fixed1 100 :=
  extendCoverage (len := 4) fixed1_96 (by decide +kernel)
theorem fixed1_rank : (fixedBlock 1).mat.rank = 84 :=
  checkedCoverage (by decide) fixed1_100 (by decide +kernel)

private theorem full1_0 : Covered (differential 1) full1 0 := by
  intro j h
  omega
private theorem full1_12 : Covered (differential 1) full1 12 :=
  extendCoverage (len := 12) full1_0 (by decide +kernel)
private theorem full1_24 : Covered (differential 1) full1 24 :=
  extendCoverage (len := 12) full1_12 (by decide +kernel)
private theorem full1_36 : Covered (differential 1) full1 36 :=
  extendCoverage (len := 12) full1_24 (by decide +kernel)
private theorem full1_48 : Covered (differential 1) full1 48 :=
  extendCoverage (len := 12) full1_36 (by decide +kernel)
private theorem full1_60 : Covered (differential 1) full1 60 :=
  extendCoverage (len := 12) full1_48 (by decide +kernel)
private theorem full1_72 : Covered (differential 1) full1 72 :=
  extendCoverage (len := 12) full1_60 (by decide +kernel)
private theorem full1_84 : Covered (differential 1) full1 84 :=
  extendCoverage (len := 12) full1_72 (by decide +kernel)
private theorem full1_96 : Covered (differential 1) full1 96 :=
  extendCoverage (len := 12) full1_84 (by decide +kernel)
private theorem full1_108 : Covered (differential 1) full1 108 :=
  extendCoverage (len := 12) full1_96 (by decide +kernel)
private theorem full1_120 : Covered (differential 1) full1 120 :=
  extendCoverage (len := 12) full1_108 (by decide +kernel)
private theorem full1_132 : Covered (differential 1) full1 132 :=
  extendCoverage (len := 12) full1_120 (by decide +kernel)
private theorem full1_135 : Covered (differential 1) full1 135 :=
  extendCoverage (len := 3) full1_132 (by decide +kernel)
theorem full1_rank : (differential 1).mat.rank = 118 :=
  checkedCoverage (by decide) full1_135 (by decide +kernel)

theorem fermat : Ranks 0 31 115 :=
  ⟨fixed0_rank, form0_rank,
    full0_rank⟩

theorem mixed : Ranks 1 34 118 :=
  ⟨fixed1_rank, form1_rank,
    full1_rank⟩

theorem fermat_rank : (differential 0).mat.rank = 115 := fermat.2.2
theorem mixed_rank : (differential 1).mat.rank = 118 := mixed.2.2

theorem fermat_nullity :
    Module.finrank ℚ (LinearMap.ker (differential 0).mat.mulVecLin) = 20 :=
  nullity 0 115 fermat_rank

theorem mixed_nullity :
    Module.finrank ℚ (LinearMap.ker (differential 1).mat.mulVecLin) = 17 :=
  nullity 1 118 mixed_rank

end PeriodFibres.Quartic.IVHS
