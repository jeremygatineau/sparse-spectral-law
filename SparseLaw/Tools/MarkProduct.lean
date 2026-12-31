module

public import SparseLaw.Tools.ProductWeights
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic

@[expose] public section


/-! Finite independent marks. The fresh law may itself charge the base letter. -/

open Finset Function
noncomputable section
namespace SparseLaw.Marks.Product
open Loss (wsum wsum_const wsum_mono wsum_nonneg wsum_sum wsum_mul wsum_fresh)

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
  (a₀ : α) (p : α → ℝ)

def w (u : ℝ) (a : α) : ℝ := (if a = a₀ then 1 - u else 0) + u * p a

variable {u : ℝ}

lemma w_nonneg (hp : ∀ a, 0 ≤ p a) (hu : 0 ≤ u) (hu' : u ≤ 1) (a : α) :
    0 ≤ w a₀ p u a := by
  unfold w
  split <;> exact add_nonneg (by linarith) (mul_nonneg hu (hp a))

variable [Fintype α]

lemma w_total (h : ∑ a, p a = 1) (u : ℝ) : ∑ a, w a₀ p u a = 1 := by
  simp [w, sum_add_distrib, ← mul_sum, h]

def E (u : ℝ) (f : (ι → α) → ℝ) : ℝ := wsum (fun _ => w a₀ p u) f

lemma E_sum {κ : Type*} (s : Finset κ) (F : κ → (ι → α) → ℝ) :
    E a₀ p u (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, E a₀ p u (F i) := wsum_sum s F

lemma E_const (h : ∑ a, p a = 1) (u c : ℝ) :
    E a₀ p u (fun _ : ι → α => c) = c :=
  wsum_const (fun _ => w_total a₀ p h u) c

lemma E_one (h : ∑ a, p a = 1) (u : ℝ) : E a₀ p u (fun _ : ι → α => 1) = 1 :=
  E_const a₀ p h u 1

lemma E_nonneg (hp : ∀ a, 0 ≤ p a) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {f : (ι → α) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ E a₀ p u f :=
  wsum_nonneg (fun _ => w_nonneg a₀ p hp hu hu') hf

lemma E_mono (hp : ∀ a, 0 ≤ p a) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {f g : (ι → α) → ℝ} (hf : ∀ x, f x ≤ g x) : E a₀ p u f ≤ E a₀ p u g :=
  wsum_mono (fun _ => w_nonneg a₀ p hp hu hu') hf

/-- Exchange a fresh letter with the old one to move a signed weight inside the mean. -/
lemma E_update (h : ∑ a, p a = 1) (u : ℝ) (i : ι) (q : α → ℝ) (f : (ι → α) → ℝ) :
    E a₀ p u (fun x => ∑ a, q a * f (update x i a)) =
      ∑ x : ι → α, (∏ j ∈ univ.erase i, w a₀ p u (x j)) * q (x i) * f x := by
  let e : ((ι → α) × α) → ((ι → α) × α) := fun z => (update z.1 i z.2, z.1 i)
  have he : Involutive e := fun z => by simp [e]
  let G : ((ι → α) × α) → ℝ := fun z =>
    (∏ j ∈ univ.erase i, w a₀ p u (z.1 j)) * q (z.1 i) * f z.1 * w a₀ p u z.2
  have hs : (∑ z, G (e z)) = ∑ z, G z := Equiv.sum_comp he.toPerm G
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := G)] at hs
  simp only [G, ← mul_sum, w_total a₀ p h, mul_one] at hs
  refine Eq.trans ?_ hs
  unfold E wsum
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, ← mul_prod_erase _ _ (mem_univ i)]
  refine sum_congr rfl fun a _ => ?_
  have hr : ∏ j ∈ univ.erase i, w a₀ p u (update x i a j) =
      ∏ j ∈ univ.erase i, w a₀ p u (x j) :=
    prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  simp only [e, update_self, hr]
  ring

/-- The exact derivative evaluates the difference with the chosen site erased. -/
theorem E_deriv (h : ∑ a, p a = 1) {U : ℝ → ℝ} {U' t : ℝ} (hU : HasDerivAt U U' t)
    {f : ℝ → (ι → α) → ℝ} {f' : (ι → α) → ℝ}
    (hf : ∀ x, HasDerivAt (fun s => f s x) (f' x) t) :
    HasDerivAt (fun s => E a₀ p (U s) (f s))
      (E a₀ p (U t) f' + U' * E a₀ p (U t) (fun x =>
        ∑ i, ∑ a, p a * (f t (update x i a) - f t (update x i a₀)))) t := by
  let q := fun a => p a - if a = a₀ then 1 else 0
  have hw (a : α) : HasDerivAt (fun s => w a₀ p (U s) a) (U' * q a) t := by
    by_cases ha : a = a₀
    · simpa [w, q, ha, mul_sub, sub_eq_add_neg, mul_add, add_comm, Pi.add_def] using
        (hU.const_sub 1).add (hU.mul_const (p a))
    · simpa [w, q, ha] using hU.mul_const (p a)
  have hd (i : ι) (x : ι → α) :
      ∑ a, p a * (f t (update x i a) - f t (update x i a₀)) =
      ∑ a, q a * f t (update x i a) := by
    simp [q, mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, h, ite_mul]
  refine (HasDerivAt.fun_sum fun x _ =>
    (HasDerivAt.fun_finsetProd fun i _ => hw (x i)).mul (hf x)).congr_deriv ?_
  simp only [hd]
  rw [E_sum]
  simp only [E_update a₀ p h]
  rw [sum_add_distrib, add_comm]
  congr 1
  simp only [sum_mul, smul_eq_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

lemma E_coord (h : ∑ a, p a = 1) (u : ℝ) (i : ι) (g : α → ℝ) :
    E a₀ p u (fun x => g (x i)) = ∑ a, w a₀ p u a * g a := by
  have hf := wsum_fresh (w := fun _ => w a₀ p u) i (fun x => g (x i))
  simp only [update_self, w_total a₀ p h, one_mul] at hf
  exact hf.symm.trans (E_const a₀ p h u _)

/-- A mark can redraw the base letter, so the observed count can be smaller. -/
lemma E_active_le (hp : ∀ a, 0 ≤ p a) (h : ∑ a, p a = 1) (hu : 0 ≤ u) :
    E a₀ p u (fun x : ι → α => ∑ i, if x i = a₀ then 0 else 1) ≤ Fintype.card ι * u := by
  rw [E_sum]
  calc
    _ ≤ ∑ _i : ι, u := by
      refine sum_le_sum fun i _ => ?_
      rw [E_coord a₀ p h u i (fun a => if a = a₀ then 0 else 1)]
      calc
        _ ≤ ∑ a, u * p a := by
          refine sum_le_sum fun a _ => ?_
          by_cases ha : a = a₀
          · simp only [ha, ite_true, mul_zero]
            exact mul_nonneg hu (hp _)
          · simp [w, ha]
        _ = u := by rw [← mul_sum, h, mul_one]
    _ = _ := by simp

/-- Two local tests agreeing on blank sites pay only for the occupied sites. -/
lemma E_discrepancy (hp : ∀ a, 0 ≤ p a) (h : ∑ a, p a = 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (F G : ι → (ι → α) → ℝ)
    (he : ∀ i x, x i = a₀ → F i x = G i x) (hb : ∀ i x, |F i x - G i x| ≤ C) :
    |E a₀ p u (fun x => ∑ i, F i x) - E a₀ p u (fun x => ∑ i, G i x)| ≤
      C * Fintype.card ι * u := by
  have hs : E a₀ p u (fun x => ∑ i, F i x) - E a₀ p u (fun x => ∑ i, G i x) =
      E a₀ p u (fun x => ∑ i, (F i x - G i x)) := by
    simp only [E, wsum, sum_sub_distrib, mul_sub]
  rw [hs, mul_assoc]
  calc
    _ ≤ E a₀ p u (fun x => |∑ i, (F i x - G i x)|) := by
      unfold E wsum
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
      rw [abs_mul, abs_of_nonneg (prod_nonneg fun _ _ => w_nonneg a₀ p hp hu hu' _)]
    _ ≤ E a₀ p u (fun x : ι → α => C * ∑ i, if x i = a₀ then 0 else 1) := by
      refine E_mono a₀ p hp hu hu' fun x => ?_
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      by_cases hi : x i = a₀
      · simp [hi, he i x hi]
      · simpa [hi] using hb i x
    _ ≤ _ := by
      rw [E, wsum_mul]
      exact mul_le_mul_of_nonneg_left (E_active_le a₀ p hp h hu) hC

omit [DecidableEq α] in
private lemma abs_mean_sub {B : ℝ} (hp : ∀ a, 0 ≤ p a) (h : ∑ a, p a = 1)
    (f g : α → ℝ) (hf : ∀ a, |f a| ≤ B) (hg : ∀ a, |g a| ≤ B) :
    |(∑ a, p a * f a) - ∑ a, p a * g a| ≤ 2 * B := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a, p a * (2 * B) := by
      refine sum_le_sum fun a _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hp a)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (hp a)
      linarith [hf a, hg a]
    _ = _ := by rw [← sum_mul, h, one_mul]

/-- The difference may use any action of the fresh mark on the sample. -/
theorem E_erase_bound (hp : ∀ a, 0 ≤ p a) (h : ∑ a, p a = 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (D : ι → α → (ι → α) → ℝ) (hb : ∀ i a x, |D i a x| ≤ B) :
    |E a₀ p u (fun x => ∑ i, ∑ a, p a * D i a (update x i a₀)) -
      E a₀ p u (fun x => ∑ i, ∑ a, p a * D i a x)| ≤ 2 * B * Fintype.card ι * u := by
  refine E_discrepancy a₀ p hp h hu hu' (by positivity)
    (fun i x => ∑ a, p a * D i a (update x i a₀)) (fun i x => ∑ a, p a * D i a x) ?_ ?_
  · intro i x hi
    rw [← hi, update_eq_self]
  · exact fun i x => abs_mean_sub p hp h _ _ (fun a => hb i a _) (fun a => hb i a _)

/-- In particular, adding an edge may change both terms of the difference. -/
theorem E_action_bound (hp : ∀ a, 0 ≤ p a) (h : ∑ a, p a = 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {B : ℝ} (f : (ι → α) → ℝ) (hb : ∀ x, |f x| ≤ B)
    (act : ι → α → (ι → α) → (ι → α)) :
    |E a₀ p u (fun x => ∑ i, ∑ a, p a *
        (f (act i a (update x i a₀)) - f (update x i a₀))) -
      E a₀ p u (fun x => ∑ i, ∑ a, p a * (f (act i a x) - f x))| ≤
      4 * B * Fintype.card ι * u := by
  have hB := (abs_nonneg _).trans (hb (fun _ => a₀))
  rw [show 4 * B = 2 * (2 * B) by ring]
  refine E_erase_bound a₀ p hp h hu hu' (by positivity) (fun i a x => f (act i a x) - f x) ?_
  exact fun i a x => (abs_sub _ _).trans (by linarith [hb (act i a x), hb x])

/-- For replacement, the fresh term cancels, so only the subtracted test changes. -/
theorem E_replace_bound (hp : ∀ a, 0 ≤ p a) (h : ∑ a, p a = 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {B : ℝ} (f : (ι → α) → ℝ) (hb : ∀ x, |f x| ≤ B) :
    |E a₀ p u (fun x => ∑ i, ∑ a, p a * (f (update x i a) - f (update x i a₀))) -
      E a₀ p u (fun x => ∑ i, ∑ a, p a * (f (update x i a) - f x))| ≤
      2 * B * Fintype.card ι * u := by
  have hB := (abs_nonneg _).trans (hb (fun _ => a₀))
  refine E_discrepancy a₀ p hp h hu hu' (by positivity)
    (fun i x => ∑ a, p a * (f (update x i a) - f (update x i a₀)))
    (fun i x => ∑ a, p a * (f (update x i a) - f x)) ?_ ?_
  · intro i x hi
    rw [← hi, update_eq_self]
  · intro i x
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h, one_mul, sub_sub_sub_cancel_left]
    exact (abs_sub _ _).trans (by linarith [hb x, hb (update x i a₀)])

end SparseLaw.Marks.Product
