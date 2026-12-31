module

public import Mathlib.Analysis.Complex.Exponential

@[expose] public section


/-! # Finite product weights

Expectations over independent lists are written as weighted sums `wsum w f`, where the coordinate
`i` has weight `w i`. The weights need not have total mass one, so that a list law can be split
into two nonnegative parts without changing the sample space (`wsum_split`). `bsum p f` is the
expectation over independent bits with means `p`, `listLaw p` is the weight of a list of bits with
the same mean `p`, and `ind` turns an event into a number.

`wsum_step` is the form in which conditional probabilities are used: if an event leads to `E'`
unless a test on one fresh coordinate fails, then `P(E) ≤ P(E') + p P(G)`, where `G` is what is
known before the coordinate is read. -/
noncomputable section
namespace SparseLaw.Loss
open Finset Function
variable {ι κ α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α]
  {w w' u v : ι → α → ℝ} {f g : (ι → α) → ℝ}

/-- Weighted sum over all lists of coordinates. -/
def wsum (w : ι → α → ℝ) (f : (ι → α) → ℝ) : ℝ := ∑ x, (∏ i, w i (x i)) * f x

/-- Positivity. -/
theorem wsum_nonneg (hw : ∀ i a, 0 ≤ w i a) (hf : ∀ x, 0 ≤ f x) : 0 ≤ wsum w f :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => hw _ _) (hf _)

/-- Monotonicity in `f`. -/
theorem wsum_mono (hw : ∀ i a, 0 ≤ w i a) (h : ∀ x, f x ≤ g x) : wsum w f ≤ wsum w g :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (prod_nonneg fun _ _ => hw _ _)

/-- Additivity in `f`. -/
theorem wsum_add : wsum w (fun x => f x + g x) = wsum w f + wsum w g := by
  simp only [wsum,mul_add,sum_add_distrib]

/-- Homogeneity in `f`. -/
theorem wsum_mul (c : ℝ) : wsum w (fun x => c * f x) = c * wsum w f := by
  simp only [wsum,mul_sum]; exact sum_congr rfl fun _ _ => by ring

/-- Finite sums in `f`. -/
theorem wsum_sum {σ : Type*} (s : Finset σ) (F : σ → (ι → α) → ℝ) :
    wsum w (fun x => ∑ a ∈ s, F a x) = ∑ a ∈ s, wsum w (F a) := by
  simp only [wsum,mul_sum]; exact sum_comm

/-- Independence: products of functions of one coordinate factor. -/
theorem wsum_prod (g : ι → α → ℝ) :
    wsum w (fun x => ∏ i, g i (x i)) = ∏ i, ∑ a, w i a * g i a := by
  classical
  simp only [wsum,← prod_mul_distrib]
  simpa only [Fintype.piFinset_univ] using
    (sum_prod_piFinset (univ : Finset α) (fun i a => w i a * g i a))

/-- Total mass. -/
theorem wsum_one : wsum w (fun _ => 1) = ∏ i, ∑ a, w i a := by
  simpa using wsum_prod (w := w) (fun _ _ => 1)

/-- Expectation of a constant under a probability. -/
theorem wsum_const (h : ∀ i, ∑ a, w i a = 1) (c : ℝ) : wsum w (fun _ => c) = c := by
  have := wsum_mul (w := w) (f := fun _ => 1) c
  simpa [wsum_one,h] using this

/-- The weight of a difference. -/
theorem wsum_sub (f g : (ι → α) → ℝ) : wsum w (fun x => f x - g x) = wsum w f - wsum w g := by
  simp only [wsum,mul_sub,sum_sub_distrib]

/-- A product of point masses. -/
theorem wsum_point (x : ι → α) (h1 : ∀ i, w i (x i) = 1) (h0 : ∀ i a, a ≠ x i → w i a = 0) (f : (ι → α) → ℝ) :
    wsum w f = f x := by
  rw [wsum,sum_eq_single x (fun y _ hy => ?_) (by simp)]
  · simp [h1]
  · obtain ⟨i,hi⟩ := ne_iff.mp hy
    rw [prod_eq_zero (mem_univ i) (h0 i _ hi),zero_mul]

/-- Replacing one coordinate by a fresh copy. -/
theorem wsum_fresh (i : ι) (f : (ι → α) → ℝ) :
    wsum w (fun x => ∑ a, w i a * f (update x i a)) = (∑ a, w i a) * wsum w f := by
  classical
  let e : ((ι → α) × α) → ((ι → α) × α) := fun p => (update p.1 i p.2,p.1 i)
  have he : Involutive e := fun p => by simp [e]
  let G : ((ι → α) × α) → ℝ := fun p => (∏ j, w j (p.1 j)) * (w i p.2 * f p.1)
  have h : (∑ p, G (e p)) = ∑ p, G p := Equiv.sum_comp he.toPerm G
  have l : (∑ p, G (e p)) = wsum w (fun x => ∑ a, w i a * f (update x i a)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    change (∏ j, w j (update x i a j)) * (w i (x i) * f (update x i a)) = _
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (fun j => w j (x j)) (mem_univ i)]
    have : ∏ j ∈ univ.erase i, w j (update x i a j) = ∏ j ∈ univ.erase i, w j (x j) :=
      prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
    rw [this,update_self]; ring
  rw [← l,h,Fintype.sum_prod_type]
  simp only [G,wsum,← mul_sum,← sum_mul,mul_left_comm]

open Classical in
/-- Indicator of a predicate. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

/-- Indicators are nonnegative. -/
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
/-- Indicators are at most one. -/
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num
/-- The indicator of a true statement. -/
theorem ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind,h]
/-- The indicator of a false statement. -/
theorem ind_false {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind,h]
/-- Indicators respect implications. -/
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp,ind_true (h hp)]
  · rw [ind_false hp]; exact ind_nonneg q
/-- Union bound for two events. -/
theorem ind_or (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind,hp,hq]

/-- Intersection of two events. -/
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind,hp,hq]
/-- Union bound. -/
theorem ind_exists {σ : Type*} [Fintype σ] (P : σ → Prop) : ind (∃ a, P a) ≤ ∑ a, ind (P a) := by
  by_cases h : ∃ a, P a
  · obtain ⟨a,ha⟩ := h
    rw [ind_true ⟨a,ha⟩,← ind_true ha]
    exact single_le_sum (f := fun a => ind (P a)) (fun _ _ => ind_nonneg _) (mem_univ a)
  · rw [ind_false h]; exact sum_nonneg fun _ _ => ind_nonneg _

/-- Markov's inequality. -/
theorem markov (hw : ∀ i a, 0 ≤ w i a) (hf : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 < c) :
    wsum w (fun x => ind (c < f x)) ≤ wsum w f / c := by
  rw [div_eq_inv_mul,← wsum_mul]
  refine wsum_mono hw fun x => ?_
  rw [← div_eq_inv_mul]
  by_cases h : c < f x
  · rw [ind_true h]; exact ((one_lt_div hc).mpr h).le
  · rw [ind_false h]; exact div_nonneg (hf x) hc.le

/-- One step of an exploration. The event `G` does not depend on the coordinate `i`, and the test
on this coordinate fails with conditional probability at most `p`. -/
theorem wsum_step (hw : ∀ i a, 0 ≤ w i a) (i : ι) {E E' G F : (ι → α) → Prop} {p : ℝ}
    (old : ∀ x a, G (update x i a) ↔ G x) (step : ∀ x, E x → E' x ∨ G x ∧ F x)
    (fail : ∀ x, ∑ a, w i a * ind (F (update x i a)) ≤ p * ∑ a, w i a) :
    wsum w (fun x => ind (E x)) ≤
      wsum w (fun x => ind (E' x)) + p * wsum w (fun x => ind (G x)) := by
  have fresh : (∑ a, w i a) * wsum w (fun x => ind (G x ∧ F x)) ≤
      (∑ a, w i a) * (p * wsum w fun x => ind (G x)) := by
    rw [← wsum_fresh,← mul_assoc,← wsum_mul]
    refine wsum_mono hw fun x => ?_
    simp only [ind_and,old]
    calc _ = ind (G x) * ∑ a, w i a * ind (F (update x i a)) := by
          rw [mul_sum]; exact sum_congr rfl fun a _ => mul_left_comm _ _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left (fail x) (ind_nonneg _)).trans_eq (by ring)
  have bound : wsum w (fun x => ind (G x ∧ F x)) ≤ p * wsum w fun x => ind (G x) := by
    rcases (sum_nonneg fun a (_ : a ∈ univ) => hw i a).eq_or_lt with h | h
    · have zero (f : (ι → α) → ℝ) : wsum w f = 0 := sum_eq_zero fun x _ => by
        rw [prod_eq_zero (mem_univ i) ((sum_eq_zero_iff_of_nonneg fun a _ => hw i a).mp h.symm _
          (mem_univ _)),zero_mul]
      rw [zero,zero,mul_zero]
    · exact le_of_mul_le_mul_left fresh h
  refine le_trans ?_ (add_le_add le_rfl bound)
  rw [← wsum_add]
  exact wsum_mono hw fun x => (ind_mono (step x)).trans (ind_or _ _)

/-- Split every list law into a selected and an unselected part. -/
theorem wsum_split (f : (ι → α) → ℝ) :
    wsum (fun i a => u i a + v i a) f =
      ∑ S : Finset ι, wsum (fun i => if i ∈ S then u i else v i) f := by
  simp only [wsum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_add,sum_mul,powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  congr 1
  rw [← prod_mul_prod_compl S (fun i => (if i ∈ S then u i else v i) (x i)),compl_eq_univ_sdiff]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]
  · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_sdiff.mp hi).2]

/-- The selections containing `g` add up to the law with `g` selected. -/
theorem wsum_split_mem (g : ι) (f : (ι → α) → ℝ) :
    ∑ S : Finset ι, (if g ∈ S then wsum (fun i => if i ∈ S then u i else v i) f else 0) =
      wsum (update (fun i a => u i a + v i a) g (u g)) f := by
  have split := wsum_split (u := u) (v := update v g 0) f
  rw [show (fun i a => u i a + update v g 0 i a) = update (fun i a => u i a + v i a) g (u g) by
    funext i a; by_cases h : i = g
    · subst h; simp
    · simp [h]] at split
  rw [split]
  refine sum_congr rfl fun S _ => ?_
  by_cases hg : g ∈ S
  · rw [ite_eq_left hg]
    refine congrArg (wsum · f) (funext fun i => ?_)
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi,show i ≠ g from fun h => hi (h ▸ hg)]
  · rw [ite_eq_right hg]
    exact (sum_eq_zero fun x _ => by rw [prod_eq_zero (mem_univ g) (by simp [hg]),zero_mul]).symm

/-- Domination of the weight of one coordinate. -/
theorem wsum_le_of_coordinate (g : ι) {c : ℝ} (hw : ∀ i a, 0 ≤ w i a) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ a, w g a ≤ c * w' g a) (h : ∀ i ≠ g, w i = w' i) : wsum w f ≤ c * wsum w' f := by
  rw [wsum,wsum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hf x)
  rw [← mul_prod_erase _ _ (mem_univ g),← mul_prod_erase _ (fun i => w' i (x i)) (mem_univ g),
    ← mul_assoc,prod_congr rfl fun i hi => congrFun (h i (ne_of_mem_erase hi)) (x i)]
  exact mul_le_mul_of_nonneg_right (hg _) (prod_nonneg fun i hi => by
    rw [← h i (ne_of_mem_erase hi)]; exact hw i _)

/-- Read distinct coordinates of a probability product. -/
theorem wsum_read [DecidableEq α] (e : κ → ι) (he : Injective e) (h : ∀ i, ∑ a, w i a = 1)
    (f : (κ → α) → ℝ) : wsum w (fun x => f (x ∘ e)) = wsum (fun k => w (e k)) f := by
  have point (b : κ → α) :
      wsum w (fun x => ∏ k, if x (e k) = b k then 1 else 0) = ∏ k, w (e k) (b k) := by
    let G : ι → α → ℝ := extend e (fun k a => if a = b k then 1 else 0) 1
    have inside (k : κ) : G (e k) = fun a => if a = b k then 1 else 0 := he.extend_apply _ _ k
    have outside (i : ι) (hi : i ∉ Set.range e) : G i = 1 := extend_apply' _ _ _ hi
    have (x : ι → α) : ∏ k, (if x (e k) = b k then (1:ℝ) else 0) = ∏ i, G i (x i) :=
      Fintype.prod_of_injective e he _ _ (fun i hi => by rw [outside i hi]; rfl)
        fun k => by rw [inside]
    simp_rw [this]
    rw [wsum_prod]
    exact (Fintype.prod_of_injective e he _ _ (fun i hi => by simp [outside i hi,h])
      fun k => by simp [inside]).symm
  have expand (x : ι → α) : f (x ∘ e) = ∑ b, f b * ∏ k, if x (e k) = b k then 1 else 0 := by
    simp only [prod_boole,mem_univ,true_implies,← funext_iff (f := fun k => x (e k))]
    simp [Function.comp_def]
  simp_rw [expand]
  rw [wsum_sum]
  simp_rw [wsum_mul,point]
  exact sum_congr rfl fun b _ => mul_comm _ _

/-- Independent blocks of coordinates. -/
theorem wsum_sumType (w : ι ⊕ κ → α → ℝ) (f : (ι ⊕ κ → α) → ℝ) :
    wsum w f = wsum (fun i => w (.inl i)) fun x =>
      wsum (fun k => w (.inr k)) fun y => f (Sum.elim x y) := by
  simp only [wsum]
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow ι κ α).symm,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_sum_type,mul_assoc]
  rfl

/-- Coordinates indexed by pairs, read row by row. -/
theorem wsum_curry (w : ι × κ → α → ℝ) (f : (ι × κ → α) → ℝ) :
    wsum w f = wsum (fun i (x : κ → α) => ∏ k, w (i,k) (x k)) fun x =>
      f (fun p => x p.1 p.2) := by
  simp only [wsum]
  rw [← Equiv.sum_comp (Equiv.curry ι κ α).symm]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_prod_type]
  rfl

/-! ### Bits -/

/-- Weight of a bit with mean `p`. -/
def bitWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

/-- The weights of a bit are nonnegative. -/
theorem bit_nonneg {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) (b : Bool) : 0 ≤ bitWeight p b := by
  cases b <;> simp [bitWeight,h,h']

/-- The weights of a bit add up to one. -/
theorem bit_total (p : ℝ) : ∑ b, bitWeight p b = 1 := by simp [bitWeight]

/-- Expectation over independent bits. -/
def bsum (p : ι → ℝ) (f : (ι → Bool) → ℝ) : ℝ := wsum (fun i => bitWeight (p i)) f

/-- Weight of a list of independent bits with the same mean `p`. -/
def listLaw (p : ℝ) (x : ι → Bool) : ℝ := ∏ i, bitWeight p (x i)

omit [DecidableEq ι] in
/-- The weights of a list are nonnegative. -/
theorem listLaw_nonneg {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) (x : ι → Bool) : 0 ≤ listLaw p x :=
  prod_nonneg fun _ _ => bit_nonneg h h' _

/-- The weights of a list add up to one. -/
theorem listLaw_total (p : ℝ) : ∑ x : ι → Bool, listLaw p x = 1 := by
  simpa [wsum,listLaw] using wsum_const (w := fun _ : ι => bitWeight p) (fun _ => bit_total _) 1

end SparseLaw.Loss
