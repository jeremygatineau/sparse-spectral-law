module

public import SparseLaw.Flow.Field

@[expose] public section


/-! Local budget identities. Inserting a child divides the cavity message by
one plus the product of the two cavity messages divided by d. This correction
is exactly one minus the occupancy. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary.Tree
variable {d : ℝ≥0} {q η : ℝ} {x : Env → ℝ}

@[simp] lemma unpackSide_packSide (s : Side) : unpackSide (packSide s) = s := by
  ext i j <;> simp [unpackSide, packSide, readAt, childIndex]

@[simp] lemma unpack_pack (w : Star) : unpack (pack w) = w := by
  have a : readAt (sideIndex false) (pack w) = packSide w.1 := by
    funext i; simp [readAt, sideIndex, pack]
  have b : readAt (sideIndex true) (pack w) = packSide w.2 := by
    funext i
    simp only [readAt, sideIndex, Bool.toNat_true, pack, show (2*i+1)%2 ≠ 0 by omega,
      ite_false, show (2*i+1)/2 = i by omega]
  simp [unpack, a, b]

lemma sum_skip (f : ℕ → ℝ) {i n : ℕ} (hi : i < n) :
    (∑ j ∈ Finset.range (n-1), f (skip i j)) + f i = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [Nat.add_sub_cancel, Finset.sum_range_succ f]
    by_cases h : i = n
    · subst i
      exact congrArg (· + f n) (Finset.sum_congr rfl fun j hj => by
        rw [skip, ite_eq_left (Finset.mem_range.mp hj)])
    have E := ih (by omega)
    obtain _ | n := n
    · omega
    rw [Finset.sum_range_succ, show skip i n = n+1 from ite_eq_right (by omega)]
    simp only [Nat.add_sub_cancel] at E
    linarith

/-- Full message at the tail, expressed using only the two cut environments. -/
def endpoint (d : ℝ≥0) (x : Env → ℝ) (e : Edge) := x e.1 * (1 - occ d x e)

lemma Solution.cavity (S : Solution d q η x) :
    ∀ᵐ w ∂roots d, ∀ i ∈ Finset.range w.1.1,
      full d q η x w = endpoint d x (cut w i) ∧
      occ d x (cut w i) = full d q η x w * x (w.1.2 i) / d := by
  have H : ∀ᵐ e ∂edges d, (x e.1 = full d q η x (unpack e.1) ∧
      η ≤ input d η x (unpack e.1).1 ∧ η ≤ input d η x (unpack e.1).2) ∧
      0 ≤ x e.1 ∧ 0 ≤ x e.2 := by
    have h := (unpack_preserving d).quasiMeasurePreserving.ae (S.eqn.and S.inputs_ge)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h, Measure.quasiMeasurePreserving_fst.ae S.nn,
      Measure.quasiMeasurePreserving_snd.ae S.nn] with e he h₁ h₂
    exact ⟨by simpa only [pack_unpack] using he, h₁, h₂⟩
  filter_upwards [ae_cut H] with w hw i hi
  obtain ⟨⟨eq,hu,hv⟩,ha,hb⟩ := hw i hi
  let s : Side := (w.1.1 - 1, w.1.2 ∘ skip i)
  have U : input d η x w.1 = input d η x s + x (w.1.2 i) / d := by
    simp only [input, s, Function.comp_apply]
    rw [← sum_skip (fun j => x (w.1.2 j)) (Finset.mem_range.mp hi)]
    ring
  simp only [cut, unpack_pack, full] at eq hu hv
  have hd := S.hd
  have hq := S.hq
  have hU : 0 ≤ input d η x s := S.he.trans hu
  have hV : 0 ≤ input d η x w.2 := S.he.trans hv
  change 0 ≤ x (w.1.2 i) at hb
  change x (cut w i).1 = input d η x w.2 / (q + input d η x s * input d η x w.2) at eq
  have he : x (cut w i).2 = x (w.1.2 i) := rfl
  unfold endpoint occ full
  rw [eq, he, U]
  constructor <;> field_simp <;> ring

/-- The row budget, with monomer η times the full row message. -/
theorem Solution.budget (S : Solution d q η x) :
    ∀ᵐ w ∂roots d, diag d q η x w + η * full d q η x w + incident (occ d x) w = 1 := by
  filter_upwards [S.cavity, S.inputs_ge] with w hw h
  have hu := S.he.trans h.1
  have hv := S.he.trans h.2
  have hq := S.hq
  have E : incident (occ d x) w = full d q η x w * (input d η x w.1 - η) := by
    unfold incident input
    rw [Finset.sum_congr rfl (fun i hi => (hw i hi).2), ← Finset.sum_div, ← Finset.mul_sum]
    ring
  rw [E]
  unfold diag full
  field_simp
  ring

/-- Column budget, reading the head environment in reverse orientation. -/
theorem Solution.budgets (S : Solution d q η x) :
    ∀ᵐ w ∂roots d, diag d q η x w + η * full d q η x w + incident (occ d x) w = 1 ∧
      diag d q η x w + η * full d q η x w.swap +
        incident (fun e => occ d x e.swap) w.swap = 1 := by
  have rev : MeasurePreserving Prod.swap (roots d) (roots d) := ⟨measurable_swap, Measure.prod_swap⟩
  filter_upwards [S.budget, rev.quasiMeasurePreserving.ae S.budget] with w h k
  exact ⟨h, by simpa only [occ_swap, diag_swap] using k⟩

theorem Solution.product (S : Solution d q η x) :
    ∀ᵐ e ∂edges d, occ d x e * (1 - occ d x e) =
      endpoint d x e * endpoint d x e.swap / d := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae S.nn,
    Measure.quasiMeasurePreserving_snd.ae S.nn] with e hu hv
  have hd := S.hd
  change 0 ≤ x e.1 at hu
  change 0 ≤ x e.2 at hv
  unfold endpoint
  rw [occ_swap]
  simp only [occ, Prod.fst_swap]
  field_simp
  ring

theorem Solution.diag_product (S : Solution d q η x) :
    ∀ᵐ w ∂roots d, diag d q η x w * (1 - diag d q η x w) =
      q * full d q η x w * full d q η x w.swap := by
  filter_upwards [S.inputs_ge] with w h
  have hu := S.he.trans h.1
  have hv := S.he.trans h.2
  have hq := S.hq
  simp only [diag, full, Prod.fst_swap, Prod.snd_swap, mul_comm (input d η x w.2) (input d η x w.1)]
  field_simp
  ring

end SparseLaw.Flow
