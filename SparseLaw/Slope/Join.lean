module

public import SparseLaw.Slope.InputVary
public import SparseLaw.Slope.Build
public import SparseLaw.Slope.Global

@[expose] public section


/-! # Two secant states with a common reference law -/

namespace SparseLaw.Slope
open MessageLaw Filter
open scoped NNReal

theorem Box.join_states {d : ℝ≥0} {l u : ℝ} (B : Box d l u) :
    ∃ A K c : ℝ, 0 < A ∧ 0 < K ∧ 0 < c ∧ ∀ {δ q t r v w : ℝ}, 0 < δ → δ ≤ 1 →
      q ∈ Set.Icc l u → t ∈ Set.Icc l u → r ∈ Set.Icc l u →
      v ∈ Set.Ioc 0 B.v₀ → w ∈ Set.Ioc 0 B.v₀ → t ≠ q → r ≠ q →
      |t-q| ≤ c*δ → |r-q| ≤ c*δ → |v-w| ≤ c*δ →
      ∃ R₀ : FiniteLaw, Nonempty (State B q t v A K δ R₀) ∧
        Nonempty (State B q r w A K δ R₀) := by
  obtain ⟨D₀,hD,lip⟩ := B.global_lip
  obtain ⟨A,K,b,ha,hk,hb,build⟩ := B.build_state (D₀+1) (by linarith)
  obtain ⟨F,hF,vary⟩ := base_vary d B.M B.hd B.hM
  have cp := zero_lt_one.trans_le B.hC
  let c := b/(F+B.C*(D₀+1))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨A,K,c,ha,hk,hc,?_⟩
  intro δ q t r v w hδ hδ₁ hq ht hr hv hw nt nr st sr sw
  have small : c*δ ≤ b*δ := by
    apply mul_le_mul_of_nonneg_right _ hδ.le
    exact div_le_self hb.le (le_add_of_le_of_nonneg hF (by positivity))
  have sec {x y : ℝ} (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Ioc 0 B.v₀) (ne : x ≠ q) :
      ∀ᶠ n : ℕ in atTop, disc (law d n q y) (law d n x y) ≤ (D₀+1)*|x-q| := by
    simpa only [sub_self, abs_zero, add_zero, abs_sub_comm q x, add_mul, one_mul] using
      lip hq hx hy hy _ (abs_pos.mpr (sub_ne_zero.mpr ne))
  obtain ⟨n,hn,left,right,ltv,lrw,width⟩ := ((eventually_ge_atTop B.n₀).and
    ((build δ hδ hδ₁ hq ht hv nt (st.trans small)).and
    ((build δ hδ hδ₁ hq hr hw nr (sr.trans small)).and
    ((sec ht hv nt).and ((sec hr hw nr).and (lip hq hq hv hw _ (mul_pos hc hδ))))))).exists
  let L := B.slots hn v hv.1
  let T := B.slots hn w hw.1
  let P := law d n q v
  let Q := law d n q w
  have lv : L.v ≤ 1 := hv.2.trans B.vt
  have tw : T.v ≤ 1 := hw.2.trans B.vt
  have qp := B.lp.trans_le hq.1
  have mp := (B.estimate hn hq hv L rfl rfl qp).2.1
  have mq := (B.estimate hn hq hw T rfl rfl qp).2.1
  refine ⟨base L P, left L rfl rfl _ ?_ ltv, right T rfl rfl _ ?_ lrw⟩
  · exact (disc_le fun _ _ => by simp [action, P]).trans (mul_pos hb hδ).le
  · have pq : disc P Q ≤ (D₀+1)*(c*δ) := by
      rw [sub_self, abs_zero, zero_add] at width
      rw [add_mul, one_mul]
      exact width.trans (add_le_add_left (mul_le_mul_of_nonneg_left sw (by positivity)) _)
    have shift : disc (base L P) (base T P) ≤ F*|v-w| := vary L T rfl rfl lv tw P mp
    have input := (B.input T rfl tw P Q mp mq 0 ⟨le_rfl,zero_le_one⟩).2.2.2.1
    refine (disc_triangle _ (base T P) _).trans ((add_le_add
      (shift.trans (mul_le_mul_of_nonneg_left sw (by positivity)))
      (input.trans (mul_le_mul_of_nonneg_left pq cp.le))).trans ?_)
    rw [← mul_assoc B.C, ← add_mul, ← mul_assoc]
    unfold c
    exact le_of_eq (by rw [mul_div_cancel₀ _ (by positivity : F+B.C*(D₀+1) ≠ 0)])

end SparseLaw.Slope
