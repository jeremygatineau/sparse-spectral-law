module

public import SparseLaw.Agenda.ClosedSets
public import SparseLaw.Agenda.Remarks
public import SparseLaw.Agenda.Zero
public import Verified

@[expose] public section


/-! # The size of the largest strong component

Let d > 1 and let s be the positive solution of s = 1 - exp(-d s). The largest strong component of the random digraph
with edge probability d/n has (s²+o(1))n vertices in probability (`giant_size`), and no second component has a positive
fraction of the vertices (`giant_only`). This is a known theorem: Karp, Random Struct. Algorithms 1 (1990) 73-93,
doi:10.1002/rsa.3240010106. Both parts are Theorem 1 of Bloznelis, Götze, Jaworski, arXiv:0911.3013v1, for one type
of vertices. The proof here uses first moments and, in the
second step, the theorem of Coste and Zhu that a positive fraction of the eigenvalues is not zero.

* Let v be a vertex on a cycle. The set `out ω v` of the vertices that v reaches is fed by the empty set. A set with
  this property and at least δn vertices has (s+o(1))n vertices, because 1-exp(-d y)-y vanishes only at 0 and s
  (`fed_size`). The number of vertices v on a cycle for which `out ω v` is smaller is o(n), because its mean is bounded
  (`few_small`).
  By reversal of the edges the same holds for the set `into ω v` of the vertices that reach v.
* A positive fraction of the eigenvalues is not zero, so a positive fraction of the vertices lies on cycles
  (`many_cyclic`). Hence there is a vertex for which both sets have (s+o(1))n elements.
* The set `into ω v` and the part of `out ω v` inside it depend only on the edges that end in `into ω v`. Given these,
  the rest of `out ω v` is a fed set in the complement (`split_le`). It has (1-s)s n vertices up to o(n)
  (`split_size`). So the component `into ω v ∩ out ω v` has (s-(1-s)s)n = s²n vertices up to o(n). -/
noncomputable section
open MeasureTheory Filter Topology Finset Relation
open SpectralEdge
namespace SparseLaw.Agenda

variable {d s : ℝ} {n : ℕ} {ω ω' : Bernoulli.Ω n} {u v w : Fin n}

/-- There is a path from u to v, possibly of length zero. -/
def Reach (ω : Bernoulli.Ω n) : Fin n → Fin n → Prop := ReflTransGen (Edge ω)

/-- The vertex v lies on a cycle. -/
def Cyclic (ω : Bernoulli.Ω n) (v : Fin n) : Prop := TransGen (Edge ω) v v

open Classical in
/-- The vertices that v reaches. -/
def out (ω : Bernoulli.Ω n) (v : Fin n) : Finset (Fin n) := {u | Reach ω v u}

open Classical in
/-- The vertices that reach v. -/
def into (ω : Bernoulli.Ω n) (v : Fin n) : Finset (Fin n) := {u | Reach ω u v}

open Classical in
/-- The strong component of v. -/
def component (ω : Bernoulli.Ω n) (v : Fin n) : Finset (Fin n) := {u | Reach ω v u ∧ Reach ω u v}

/-- The size of the largest strong component. -/
def largest (ω : Bernoulli.Ω n) : ℕ := univ.sup fun v => #(component ω v)

@[simp] lemma mem_out : u ∈ out ω v ↔ Reach ω v u := by simp [out]
@[simp] lemma mem_into : u ∈ into ω v ↔ Reach ω u v := by simp [into]
@[simp] lemma mem_component : u ∈ component ω v ↔ Reach ω v u ∧ Reach ω u v := by simp [component]

lemma component_eq (ω : Bernoulli.Ω n) (v : Fin n) : component ω v = out ω v ∩ into ω v := by ext; simp

/-- A component with at least two vertices contains a cycle through each of them. -/
lemma cyclic_of_two (h : 1 < #(component ω v)) : Cyclic ω v := by
  obtain ⟨w, hw, ne⟩ := exists_mem_ne h v
  obtain ⟨a, b⟩ := mem_component.1 hw
  rcases reflTransGen_iff_eq_or_transGen.1 a with e | t
  · exact (ne e).elim
  · exact t.trans_left b

/-! ### Reversal of the edges -/

/-- The graph with all edges reversed. -/
def flip (ω : Bernoulli.Ω n) : Bernoulli.Ω n := fun p => ω p.swap

lemma reach_flip : Reach (flip ω) u v ↔ Reach ω v u := by
  rw [Reach, Reach, ← reflTransGen_swap]; rfl
lemma out_flip (ω : Bernoulli.Ω n) (v : Fin n) : out (flip ω) v = into ω v := by ext; simp [reach_flip]
lemma cyclic_flip : Cyclic (flip ω) v ↔ Cyclic ω v := by
  rw [Cyclic, Cyclic, ← transGen_swap]; rfl

lemma law_flip (d : ℝ) (F : Set (Bernoulli.Ω n)) :
    (Bernoulli.law d n).real {ω | flip ω ∈ F} = (Bernoulli.law d n).real F := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin n × Fin n => Bernoulli.bit d n) (Equiv.prodComm (Fin n) (Fin n))
  have e : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin n => Bool) (Equiv.prodComm (Fin n) (Fin n))) = flip := by
    funext ω p
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin n × Fin n => Bool) (Equiv.prodComm (Fin n) (Fin n)) ω p.swap
  rw [e] at h
  exact h.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet

/-! ### Rare events -/

/-- The events B n have a probability that tends to zero. -/
def Rare (d : ℝ) (B : ∀ n, Set (Bernoulli.Ω n)) : Prop := Tendsto (fun n => (Bernoulli.law d n).real (B n)) atTop (𝓝 0)

section
variable {A B : ∀ n, Set (Bernoulli.Ω n)}

lemma Rare.union (hA : Rare d A) (hB : Rare d B) : Rare d fun n => A n ∪ B n :=
  squeeze_zero (fun _ => measureReal_nonneg) (fun _ => measureReal_union_le _ _) (by simpa using Tendsto.add hA hB)

lemma Rare.mono (hB : Rare d B) (h : ∀ᶠ n in atTop, A n ⊆ B n) : Rare d A :=
  squeeze_zero' (.of_forall fun _ => measureReal_nonneg) (h.mono fun _ h => measureReal_mono h (measure_ne_top _ _)) hB

lemma Rare.flip (hB : Rare d B) : Rare d fun n => {ω | flip ω ∈ B n} := by
  simpa only [Rare, law_flip] using hB

/-- Polynomially many events with exponentially small probabilities. -/
lemma Rare.of_exp {c : ℝ} (hc : 0 < c) (j : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, (Bernoulli.law d n).real (B n) ≤ ((n:ℝ)+1)^j*Real.exp (-(c*n))) : Rare d B := by
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) h ?_
  have := ((isLittleO_pow_exp_pos_mul_atTop (k := j) hc).tendsto_div_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds (C := (1:ℝ)))).mul_const (Real.exp c)
  rw [zero_mul] at this
  refine this.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.exp_sub]; congr 2; ring
end

/-! ### Large fed sets -/

/-- The vertices that a vertex on a cycle reaches. -/
lemma out_fed (h : Cyclic ω v) : Fed ω ∅ univ (out ω v) := by
  refine ⟨subset_univ _, fun y hy => ?_, fun y hy z hz e => ?_⟩
  · rw [empty_union]
    have t : TransGen (Edge ω) v y := by
      rcases reflTransGen_iff_eq_or_transGen.1 (mem_out.1 hy) with e | t
      · rw [e]; exact h
      · exact t
    obtain ⟨z, a, b⟩ := TransGen.tail'_iff.1 t
    exact ⟨z, mem_out.2 a, b⟩
  · rw [empty_union, mem_out] at hz
    exact (mem_sdiff.1 hy).2 (mem_out.2 (hz.tail e))

lemma Fed.union {X Y : Finset (Fin n)} (hX : Fed ω ∅ univ X) (hY : Fed ω ∅ univ Y) : Fed ω ∅ univ (X ∪ Y) := by
  simp only [Fed, empty_union, Finset.mem_sdiff, Finset.mem_univ, true_and, subset_univ, mem_union] at *
  refine ⟨fun y hy => ?_, fun y hy z hz => ?_⟩
  · rcases hy with h | h
    · obtain ⟨z, a, b⟩ := hX.1 y h; exact ⟨z, .inl a, b⟩
    · obtain ⟨z, a, b⟩ := hY.1 y h; exact ⟨z, .inr a, b⟩
  · rcases hz with h | h
    · exact hX.2 y (fun a => hy (.inl a)) z h
    · exact hY.2 y (fun a => hy (.inr a)) z h

/-- Away from its two zeros the function 1-exp(-dy)-y is bounded below. -/
lemma root_gap (hd : 0 < d) (s0 : 0 < s) (hs : s = 1-Real.exp (-(d*s))) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ c, 0 < c ∧ ∀ y, δ ≤ y → y ≤ 1 → ε ≤ |y-s| → c ≤ |1-Real.exp (-(d*y))-y| := by
  let K : Set ℝ := Set.Icc δ 1 ∩ {y | ε ≤ |y-s|}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  rcases K.eq_empty_or_nonempty with e | ne
  · exact ⟨1, one_pos, fun y a b c => absurd (show y ∈ K from ⟨⟨a, b⟩, c⟩) (by simp [e])⟩
  obtain ⟨y, hy, m⟩ := hK.exists_isMinOn ne (show ContinuousOn (fun y => |1-Real.exp (-(d*y))-y|) K by fun_prop)
  refine ⟨_, abs_pos.2 fun z => ?_, fun y a b c => m ⟨⟨a, b⟩, c⟩⟩
  have := root_unique hd (hδ.trans_le hy.1.1) s0 (by linarith) hs
  have a : ε ≤ |y-s| := hy.2
  rw [this, sub_self, abs_zero] at a; linarith

/-- The edge probability is d/n, and n(d/n)² tends to zero. -/
lemma eventually_prob (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ Bernoulli.prob d n = d/n ∧ d^2/n ≤ ε := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop d,
    (tendsto_const_div_atTop_nhds_zero_nat (d^2)).eventually_le_const hε] with n hn dn small
  exact ⟨hn, Bernoulli.prob_eq hd.le dn hn, small⟩

/-- For the edge probability d/n the number `hit` of k is close to 1-exp(-dk/n). -/
lemma hit_near (hn : 0 < n) (hp : Bernoulli.prob d n = d/n) {k : ℕ} (hk : k ≤ n) :
    |hit (Bernoulli.prob d n) k-(1-Real.exp (-(d*(k/n))))| ≤ d^2/n := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have h := hit_exp (Bernoulli.prob_nonneg d n) (Bernoulli.prob_le d n) k
  rw [hp] at h ⊢
  rw [show d*((k:ℝ)/n) = k*(d/n) by ring]
  refine h.trans ?_
  calc (k:ℝ)*(d/n)^2 ≤ n*(d/n)^2 := by gcongr
    _ = _ := by field_simp

/-- **Large fed sets have about s n vertices.** -/
theorem fed_size (hd : 0 < d) (s0 : 0 < s) (hs : s = 1-Real.exp (-(d*s))) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    Rare d fun n => {ω | ∃ X, Fed ω ∅ univ X ∧ δ*n ≤ #X ∧ ε*n < |#X-s*n|} := by
  obtain ⟨c, c0, gap⟩ := root_gap hd s0 hs hδ hε
  refine Rare.of_exp (c := c^2/16) (by positivity) 1 ?_
  filter_upwards [eventually_prob hd (half_pos c0)] with n ⟨hn, hp, small⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  classical
  let K := (range (n+1)).filter fun k : ℕ => δ*n ≤ k ∧ ε*n < |(k:ℝ)-s*n|
  calc _ ≤ (Bernoulli.law d n).real (⋃ k ∈ K, {ω | ∃ X, #X = k ∧ Fed ω ∅ univ X}) := by
        refine measureReal_mono (fun ω w => ?_) (measure_ne_top _ _)
        obtain ⟨X, w, a, b⟩ := w
        refine Set.mem_biUnion (x := #X) (mem_coe.2 (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ?_), a, b⟩))
          ⟨X, rfl, w⟩
        exact (card_le_univ X).trans_eq (Fintype.card_fin n)
    _ ≤ ∑ k ∈ K, (Bernoulli.law d n).real {ω | ∃ X, #X = k ∧ Fed ω ∅ univ X} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ K, Real.exp (-(c^2/16*n)) := by
        refine sum_le_sum fun k hk => (fed_le (disjoint_empty_left _) k).trans ?_
        obtain ⟨hk, a, b⟩ := mem_filter.1 hk
        have hk : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
        rw [card_empty, zero_add, card_univ, Fintype.card_fin]
        refine (bin_tail (hit_nonneg (Bernoulli.prob_nonneg d n) (Bernoulli.prob_le d n) k)
          (hit_le_one (Bernoulli.prob_le d n) k) hn hk le_rfl).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
        have g := gap (k/n) ((le_div_iff₀ n0).2 a) ((div_le_one n0).2 (by exact_mod_cast hk)) (by
          rw [show (k:ℝ)/n-s = (k-s*n)/n by field_simp, abs_div, abs_of_pos n0, le_div_iff₀ n0]; exact b.le)
        have t := hit_near hn hp hk
        generalize hit (Bernoulli.prob d n) k = h at t ⊢
        have far : c/2 ≤ |h-k/n| := by
          have := abs_sub_abs_le_abs_sub (1-Real.exp (-(d*(k/n)))-(k:ℝ)/n) (h-k/n)
          rw [show 1-Real.exp (-(d*(k/n)))-(k:ℝ)/n-(h-k/n) = -(h-(1-Real.exp (-(d*(k/n))))) by ring, abs_neg] at this
          linarith
        have sq : (c/2)^2 ≤ (h-k/n)^2 := by rw [← sq_abs (h-_)]; gcongr
        have e : ((n:ℝ)*h-k)^2/(4*n) = n*(h-k/n)^2/4 := by field_simp
        rw [e]; nlinarith
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, pow_one]
        gcongr
        exact_mod_cast (card_filter_le _ _).trans_eq (card_range _)

/-! ### Small fed sets -/

open Classical in
/-- The vertices on cycles which reach fewer than δn vertices. -/
def small (ω : Bernoulli.Ω n) (δ : ℝ) : Finset (Fin n) := {v | Cyclic ω v ∧ (#(out ω v) : ℝ) < δ*n}

/-- For every η > 0 fewer than ηn vertices are of this kind with high probability, because their number has a bounded
mean. The threshold is δ = (d-1)/(d(1+d)). -/
theorem few_small (hd : 1 < d) {η : ℝ} (hη : 0 < η) :
    Rare d fun n => {ω | η*n ≤ #(small ω ((d-1)/(d*(1+d))))} := by
  have d0 : 0 < d := one_pos.trans hd
  set δ := (d-1)/(d*(1+d)) with hδ
  let μ := (1+d)/2
  have μ1 : 1 < μ := by simp only [μ]; linarith
  have r0 : 0 ≤ μ*Real.exp (1-μ) := by positivity
  have sum : Summable fun k : ℕ => (k:ℝ)*(μ*Real.exp (1-μ))^k := by
    have : ‖μ*Real.exp (1-μ)‖ < 1 := by rw [Real.norm_of_nonneg r0]; exact rate_lt_one μ1
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 this
  let A := ∑' k : ℕ, (k:ℝ)*(μ*Real.exp (1-μ))^k
  have lim : Tendsto (fun n : ℕ => A/η/n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ lim
  filter_upwards [eventually_prob d0 one_pos] with n ⟨hn, hp, _⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  classical
  let P := Bernoulli.law d n
  let g (k : ℕ) : ℝ := if (k:ℝ) < δ*n then k else 0
  have g0 (k : ℕ) : 0 ≤ g k := by simp only [g]; split_ifs <;> positivity
  -- a set X belongs to at most |X| vertices
  have point (ω : Bernoulli.Ω n) : (#(small ω δ) : ℝ) ≤
      ∑ X ∈ univ.powerset, {ω | Fed ω ∅ univ X}.indicator (fun _ => g #X) ω := by
    have maps : ∀ v ∈ small ω δ, out ω v ∈ univ.powerset := fun v _ => mem_powerset.2 (subset_univ _)
    rw [card_eq_sum_card_fiberwise maps]
    push_cast
    refine sum_le_sum fun X _ => ?_
    rcases ((small ω δ).filter fun v => out ω v = X).eq_empty_or_nonempty with e | ⟨v, hv⟩
    · rw [e]; simp only [card_empty, Nat.cast_zero]; exact Set.indicator_nonneg (fun _ _ => g0 _) _
    · obtain ⟨hv, e⟩ := mem_filter.1 hv
      have hv := (mem_filter.1 hv).2
      rw [Set.indicator_of_mem (show ω ∈ {ω | Fed ω ∅ univ X} from e ▸ out_fed hv.1)]
      simp only [g, ← e, hv.2, ite_true]
      refine Nat.cast_le.2 (card_le_card fun w hw => ?_)
      rw [← (mem_filter.1 hw).2]; exact mem_out.2 .refl
  have mean : ∫ ω, (#(small ω δ) : ℝ) ∂P ≤ A := by
    calc _ ≤ ∫ ω, ∑ X ∈ univ.powerset, {ω | Fed ω ∅ univ X}.indicator (fun _ => g #X) ω ∂P :=
          integral_mono .of_finite .of_finite point
      _ = ∑ X ∈ (univ : Finset (Fin n)).powerset, g #X*(hit (Bernoulli.prob d n) #X^#X*
            (1-hit (Bernoulli.prob d n) #X)^(n-#X)) := by
          rw [integral_finsetSum _ fun _ _ => .of_finite]
          refine sum_congr rfl fun X _ => ?_
          rw [integral_indicator_const _ (Set.toFinite _).measurableSet,
            fed_prob (subset_univ X) (disjoint_empty_left _)]
          simp only [card_empty, zero_add, card_univ, Fintype.card_fin, smul_eq_mul]; ring
      _ = ∑ k ∈ range (n+1), g k*bin n k (hit (Bernoulli.prob d n) k) := by
          rw [sum_powerset_apply_card
            (fun k => g k*(hit (Bernoulli.prob d n) k^k*(1-hit (Bernoulli.prob d n) k)^(n-k))),
            card_univ, Fintype.card_fin]
          refine sum_congr rfl fun k _ => ?_
          rw [nsmul_eq_mul, bin]; ring
      _ ≤ ∑ k ∈ range (n+1), (k:ℝ)*(μ*Real.exp (1-μ))^k := by
          refine sum_le_sum fun k _ => ?_
          by_cases hk : (k:ℝ) < δ*n
          swap
          · simp only [g, hk, ite_false, zero_mul]; positivity
          simp only [g, hk, ite_true]
          have q0 := Bernoulli.prob_nonneg d n
          have q1 := Bernoulli.prob_le d n
          have h0 := hit_nonneg q0 q1 k
          refine mul_le_mul_of_nonneg_left (bin_small h0 (hit_le_one q1 k) μ1 ?_) k.cast_nonneg
          have a := hit_lower q0 q1 k
          rw [hp] at a h0 ⊢
          have b : 1+k*(d/n) ≤ 2*d/(1+d) := by
            have := mul_le_mul_of_nonneg_right hk.le (show 0 ≤ d/n by positivity)
            refine (add_le_add le_rfl this).trans_eq ?_
            rw [hδ]; field_simp; ring
          have c := mul_le_mul_of_nonneg_right (a.trans (mul_le_mul_of_nonneg_right b h0)) n0.le
          rw [show (k:ℝ)*(d/n)*n = d*k by field_simp] at c
          have e : d*(μ*k) ≤ d*(n*hit (d/n) k) := by
            calc _ = μ*(d*k) := by ring
              _ ≤ μ*(2*d/(1+d)*hit (d/n) k*n) := by gcongr
              _ = _ := by simp only [μ]; field_simp
          exact le_of_mul_le_mul_left e d0
      _ ≤ A := sum.sum_le_tsum _ fun k _ => by positivity
  have m := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => (#(small ω δ) : ℝ))
    (.of_forall fun _ => Nat.cast_nonneg _) .of_finite (η*n)
  rw [div_div, le_div_iff₀ (by positivity), mul_comm]
  exact m.trans mean

/-! ### Vertices on cycles -/

/-- A packed vertex lies on a cycle. -/
lemma packed_cyclic {S : Finset (Fin n)} (h : Packed (Edge ω) S) (hv : v ∈ S) : Cyclic ω v := by
  obtain ⟨σ, inv, edge⟩ := h
  have pow (m : ℕ) : (σ^m) v ∈ S ∧ TransGen (Edge ω) v ((σ^(m+1)) v) := by
    induction m with
    | zero => exact ⟨hv, .single (by simpa using edge v hv)⟩
    | succ m ih =>
      have mem : (σ^(m+1)) v ∈ S := by rw [pow_succ', Equiv.Perm.mul_apply]; exact inv _ ih.1
      refine ⟨mem, ih.2.tail ?_⟩
      rw [pow_succ' σ (m+1), Equiv.Perm.mul_apply]; exact edge _ mem
  have := (pow (orderOf σ-1)).2
  rwa [Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one] at this

open Classical in
/-- **A positive fraction of the vertices lies on cycles**, because a positive fraction of the eigenvalues is not
zero. -/
theorem many_cyclic (hd : 1 < d) : ∃ b, 0 < b ∧ Rare d fun n => {ω | (#{v | Cyclic ω v} : ℝ) < b*n} := by
  obtain ⟨b, b0, lim⟩ := (Verified.results hd).2.2 0 (Real.sqrt_pos.2 (one_pos.trans hd))
  refine ⟨b, b0, Rare.mono (B := fun n => {ω | ModelEdge.proportion 0 ω < b}) ?_ ?_⟩
  · have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
    rwa [ENNReal.toReal_zero] at this
  filter_upwards [eventually_gt_atTop 0] with n hn ω h
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have h : (#{v | Cyclic ω v} : ℝ) < b*n := h
  change ((#{i | 0 < ‖ModelEdge.eig ω i‖} : ℕ) : ℝ)/n < b
  rw [div_lt_iff₀ n0]
  refine lt_of_le_of_lt (Nat.cast_le.2 ?_) h
  obtain ⟨S, pack, card⟩ := exists_packed (Edge ω)
  have a : #S ≤ #{v | Cyclic ω v} := card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, packed_cyclic pack hv⟩
  have z := le_zeros ω
  have c := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => ModelEdge.eig ω i = 0
  rw [card_univ, Fintype.card_fin] at c
  unfold zeros at z
  simp only [norm_pos_iff, ne_eq]
  omega

/-! ### The two sets of one vertex -/

/-- Let ω and ω' have the same edges into the set of the vertices that reach v in ω. Then each of these vertices
reaches v in ω' as well. -/
lemma Reach.congr (e : ∀ x, ∀ y ∈ into ω v, ω (x, y) = ω' (x, y)) (h : Reach ω u v) : Reach ω' u v := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head a b ih => exact .head (show Edge ω' _ _ from (e _ _ (mem_into.2 b)).symm.trans a) ih

lemma into_congr (e : ∀ x, ∀ y ∈ into ω v, ω (x, y) = ω' (x, y)) : into ω' v = into ω v := by
  ext u
  rw [mem_into, mem_into]
  refine ⟨fun h => ?_, Reach.congr e⟩
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head a b ih => exact .head (show Edge ω _ _ from (e _ _ (mem_into.2 ih)).trans a) ih

/-- Under the same assumption v reaches in ω' every vertex of this set that it reaches in ω. A path from v to such a
vertex uses only edges into the set. -/
lemma Reach.congr_out (e : ∀ x, ∀ y ∈ into ω v, ω (x, y) = ω' (x, y)) (h : Reach ω v u) (hu : u ∈ into ω v) :
    Reach ω' v u := by
  induction h with
  | refl => exact .refl
  | tail a b ih =>
    exact (ih (mem_into.2 (.head b (mem_into.1 hu)))).tail (show Edge ω' _ _ from (e _ _ hu).symm.trans b)

/-- **The rest of `out ω v` is a fed set in the complement of `into ω v`.** So `into ω v`, the component and the rest
have the sizes a, c and x with probability at most `bin (n-a) x h`, where h = `hit` of c+x. -/
theorem split_le (d : ℝ) (v : Fin n) (a c x : ℕ) :
    (Bernoulli.law d n).real {ω | #(into ω v) = a ∧ #(component ω v) = c ∧ #(out ω v \ into ω v) = x} ≤
      bin (n-a) x (hit (Bernoulli.prob d n) (c+x)) := by
  classical
  let P := Bernoulli.law d n
  let F (y : Finset (Fin n) × Finset (Fin n)) : Set (Bernoulli.Ω n) := {ω | (into ω v, component ω v) = y}
  let G (y : Finset (Fin n) × Finset (Fin n)) : Set (Bernoulli.Ω n) := {ω | ∃ X, #X = x ∧ Fed ω y.2 y.1ᶜ X}
  let Y : Finset (Finset (Fin n) × Finset (Fin n)) := {y | #y.1 = a ∧ #y.2 = c ∧ y.2 ⊆ y.1}
  have β0 : 0 ≤ bin (n-a) x (hit (Bernoulli.prob d n) (c+x)) := by
    have := hit_nonneg (Bernoulli.prob_nonneg d n) (Bernoulli.prob_le d n) (c+x)
    have := sub_nonneg.2 (hit_le_one (Bernoulli.prob_le d n) (c+x))
    unfold bin; positivity
  have ind (y) : P.real (F y ∩ G y) = P.real (F y)*P.real (G y) := by
    refine Dep.inter (I := univ ×ˢ y.1) (J := univ ×ˢ y.1ᶜ) ?_ ?_ ?_
    · rw [disjoint_left]; intro p hp hp'
      exact (mem_compl.1 (mem_product.1 hp').2) (mem_product.1 hp).2
    · intro ω ω' e h
      have h : (into ω v, component ω v) = y := h
      subst h
      have e (x) (z) (hz : z ∈ into ω v) : ω (x, z) = ω' (x, z) := e _ (mem_product.2 ⟨mem_univ _, hz⟩)
      have i := into_congr e
      refine Prod.ext i (Finset.ext fun u => ?_)
      simp only [component_eq, i, mem_inter, and_congr_left_iff, mem_out]
      exact fun hu => ⟨fun h => h.congr_out (fun x z hz => (e x z (i ▸ hz)).symm) (i ▸ hu), fun h => h.congr_out e hu⟩
    · rintro ω ω' e ⟨X, hx, sub, h, h'⟩
      have e (z) (w) (hw : w ∈ y.1ᶜ) : Edge ω z w ↔ Edge ω' z w := by
        unfold Edge; rw [e (z, w) (mem_product.2 ⟨mem_univ _, hw⟩)]
      refine ⟨X, hx, sub, fun w hw => ?_, fun w hw z hz a => h' w hw z hz ((e z w (mem_sdiff.1 hw).1).2 a)⟩
      obtain ⟨z, hz, a⟩ := h w hw
      exact ⟨z, hz, (e z w (sub hw)).1 a⟩
  calc _ ≤ P.real (⋃ y ∈ Y, F y ∩ G y) := by
        refine measureReal_mono (fun ω w => ?_) (measure_ne_top _ _)
        obtain ⟨ha, hc, hx⟩ := w
        have sub : component ω v ⊆ into ω v := by rw [component_eq]; exact inter_subset_right
        refine Set.mem_biUnion (x := (into ω v, component ω v)) (mem_coe.2 (mem_filter.2 ⟨mem_univ _, ha, hc, sub⟩))
          ⟨rfl, out ω v \ into ω v, hx, ?_⟩
        have un : component ω v ∪ (out ω v \ into ω v) = out ω v := by
          rw [component_eq, union_comm]; exact sdiff_union_inter _ _
        refine ⟨fun y hy => mem_compl.2 (mem_sdiff.1 hy).2, fun y hy => ?_, fun y hy z hz e => ?_⟩
        · obtain ⟨o, i⟩ := mem_sdiff.1 hy
          simp only [un]
          rcases ReflTransGen.cases_tail_iff _ _ _ |>.1 (mem_out.1 o) with e | ⟨z, r, e⟩
          · exact (i (e ▸ mem_into.2 .refl)).elim
          · exact ⟨z, mem_out.2 r, e⟩
        · simp only [un] at hz
          obtain ⟨i, o⟩ := mem_sdiff.1 hy
          exact o (mem_sdiff.2 ⟨mem_out.2 ((mem_out.1 hz).tail e), mem_compl.1 i⟩)
    _ ≤ ∑ y ∈ Y, P.real (F y ∩ G y) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ y ∈ Y, P.real (F y)*bin (n-a) x (hit (Bernoulli.prob d n) (c+x)) := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨ha, hc, sub⟩ := (mem_filter.1 hy).2
        rw [ind]
        refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        have := fed_le (d := d) (C := y.2) (T := y.1ᶜ) (disjoint_left.2 fun z hz h => mem_compl.1 h (sub hz)) x
        rwa [card_compl, Fintype.card_fin, ha, hc] at this
    _ ≤ 1*bin (n-a) x (hit (Bernoulli.prob d n) (c+x)) := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ β0
        rw [← measureReal_biUnion_finset (fun y _ z _ ne => Set.disjoint_left.2 fun ω (h : _ = y) (h' : _ = z) =>
          ne (h.symm.trans h'))
          fun _ _ => (Set.toFinite _).measurableSet]
        exact measureReal_le_one
    _ = _ := one_mul _

/-- **The size of the rest**, for all vertices at once. -/
theorem split_size (d : ℝ) {ε : ℝ} (hε : 0 < ε) : Rare d fun n => {ω | ∃ v, ε*n <
    |(n-#(into ω v))*hit (Bernoulli.prob d n) #(out ω v)-#(out ω v \ into ω v)|} := by
  refine Rare.of_exp (c := ε^2/4) (by positivity) 4 ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  classical
  let R := range (n+1)
  let Y : Finset (Fin n × ℕ × ℕ × ℕ) := (univ ×ˢ R ×ˢ R ×ˢ R).filter fun y =>
    y.2.2.2 ≤ n-y.2.1 ∧ ε*n < |(n-y.2.1)*hit (Bernoulli.prob d n) (y.2.2.1+y.2.2.2)-y.2.2.2|
  have le (X : Finset (Fin n)) : #X ≤ n := (card_le_univ X).trans_eq (Fintype.card_fin n)
  calc _ ≤ (Bernoulli.law d n).real (⋃ y ∈ Y,
        {ω | #(into ω y.1) = y.2.1 ∧ #(component ω y.1) = y.2.2.1 ∧ #(out ω y.1 \ into ω y.1) = y.2.2.2}) := by
        refine measureReal_mono (fun ω w => ?_) (measure_ne_top _ _)
        obtain ⟨v, w⟩ := w
        have mem (X : Finset (Fin n)) : #X ∈ R := mem_range.2 (Nat.lt_succ_of_le (le X))
        refine Set.mem_biUnion (x := (v, #(into ω v), #(component ω v), #(out ω v \ into ω v))) (mem_coe.2 (mem_filter.2
          ⟨by simp only [mem_product, mem_univ, mem, and_self], ?_, ?_⟩)) ⟨rfl, rfl, rfl⟩
        · have : #(into ω v)ᶜ = n-#(into ω v) := by rw [card_compl, Fintype.card_fin]
          rw [← this]; exact card_le_card fun y (hy : y ∈ out ω v \ into ω v) =>
            mem_compl.2 (Finset.mem_sdiff.1 hy).2
        · have : #(component ω v)+#(out ω v \ into ω v) = #(out ω v) := by
            rw [component_eq, add_comm]; exact card_sdiff_add_card_inter _ _
          simp only [this]; exact w
    _ ≤ ∑ y ∈ Y, _ := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ y ∈ Y, Real.exp (-(ε^2/4*n)) := by
        refine sum_le_sum fun y hy => (split_le d y.1 y.2.1 y.2.2.1 y.2.2.2).trans ?_
        obtain ⟨mem, hx, bad⟩ := mem_filter.1 hy
        have ha : y.2.1 ≤ n := by
          simp only [mem_product] at mem; exact Nat.lt_succ_iff.1 (mem_range.1 mem.2.1)
        refine (bin_tail (hit_nonneg (Bernoulli.prob_nonneg d n) (Bernoulli.prob_le d n) _)
          (hit_le_one (Bernoulli.prob_le d n) _) hn hx (Nat.sub_le _ _)).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
        rw [Nat.cast_sub ha, le_div_iff₀ (by positivity), ← sq_abs (_-_)]
        calc ε^2/4*n*(4*n) = (ε*n)^2 := by ring
          _ ≤ _ := by gcongr
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        have := card_filter_le (univ ×ˢ R ×ˢ R ×ˢ R) fun y : Fin n × ℕ × ℕ × ℕ =>
          y.2.2.2 ≤ n-y.2.1 ∧ ε*n < |(n-y.2.1)*hit (Bernoulli.prob d n) (y.2.2.1+y.2.2.2)-y.2.2.2|
        simp only [card_product, card_univ, Fintype.card_fin, R, card_range] at this
        have : #Y ≤ (n+1)^4 := this.trans (by
          calc n*((n+1)*((n+1)*(n+1))) ≤ (n+1)*((n+1)*((n+1)*(n+1))) := by gcongr; omega
            _ = _ := by ring)
        exact_mod_cast this

/-! ### The largest component -/

/-- The size of a component, from the sizes of the two sets of one of its vertices. -/
lemma component_size (hd : 0 < d) (s0 : 0 < s) (hs : s = 1-Real.exp (-(d*s))) {ε : ℝ} (hn : 0 < n)
    (hp : Bernoulli.prob d n = d/n) (small : d^2/n ≤ ε) (a : |(#(into ω v) : ℝ)-s*n| ≤ ε*n)
    (b : |(#(out ω v) : ℝ)-s*n| ≤ ε*n)
    (x : |(n-#(into ω v))*hit (Bernoulli.prob d n) #(out ω v)-#(out ω v \ into ω v)| ≤ ε*n) :
    |(#(component ω v) : ℝ)-s^2*n| ≤ (4+d)*ε*n := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have le (X : Finset (Fin n)) : #X ≤ n := (card_le_univ X).trans_eq (Fintype.card_fin n)
  have s1 : s < 1 := by linarith [Real.exp_pos (-(d*s))]
  have card : (#(component ω v) : ℝ)+#(out ω v \ into ω v) = #(out ω v) := by
    rw [component_eq, add_comm, ← Nat.cast_add, card_sdiff_add_card_inter]
  have near := hit_near hn hp (le (out ω v))
  have an : (#(into ω v) : ℝ) ≤ n := by exact_mod_cast le _
  have a0 : (0:ℝ) ≤ #(into ω v) := Nat.cast_nonneg _
  have lip : |Real.exp (-(d*s))-Real.exp (-(d*(#(out ω v)/n)))| ≤ d*ε := by
    have t : |(#(out ω v) : ℝ)/n-s| ≤ ε := by
      rw [show (#(out ω v) : ℝ)/n-s = (#(out ω v)-s*n)/n by field_simp, abs_div, abs_of_pos n0, div_le_iff₀ n0]; exact b
    have key {x y : ℝ} (hx : 0 ≤ x) (xy : x ≤ y) : |Real.exp (-x)-Real.exp (-y)| ≤ y-x := by
      rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg xy)))]
      have h1 := Real.add_one_le_exp (-(y-x))
      have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h3 : Real.exp (-y) = Real.exp (-x)*Real.exp (-(y-x)) := by rw [← Real.exp_add]; ring_nf
      have h4 := Real.exp_pos (-x)
      rw [h3]; nlinarith
    have t := abs_le.1 t
    rcases le_total s ((#(out ω v) : ℝ)/n) with l | l
    · refine (key (by positivity) (by gcongr)).trans ?_
      nlinarith
    · rw [abs_sub_comm]
      refine (key (mul_nonneg hd.le (div_nonneg (Nat.cast_nonneg _) n0.le)) (by gcongr)).trans ?_
      nlinarith
  set A : ℝ := (#(into ω v) : ℝ)
  set B : ℝ := (#(out ω v) : ℝ)
  set h := hit (Bernoulli.prob d n) #(out ω v)
  have hh : |h-s| ≤ ε+d*ε := by
    calc _ = |(h-(1-Real.exp (-(d*(B/n)))))+(Real.exp (-(d*s))-Real.exp (-(d*(B/n))))| := by
          congr 1; conv_lhs => rw [hs]
          ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (near.trans small) lip)
  have t1 : |(n-A)*(h-s)| ≤ n*(ε+d*ε) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 an)]; gcongr; linarith
  have t2 : |s*(A-s*n)| ≤ ε*n := by
    rw [abs_mul, abs_of_pos s0]; exact (mul_le_of_le_one_left (abs_nonneg _) s1.le).trans a
  rw [abs_le] at *
  constructor <;> nlinarith

/-- **Known theorem** (Karp; Bloznelis, Götze, Jaworski, arXiv:0911.3013v1, Theorem 1). The largest strong component
has s²n vertices to leading order: its size divided by n converges to
s² in probability. -/
theorem giant_size (hd : 1 < d) (s0 : 0 < s) (hs : s = 1-Real.exp (-(d*s))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Bernoulli.law d n).real {ω | ε < |(largest ω : ℝ)/n-s^2|}) atTop (𝓝 0) := by
  have d0 : 0 < d := one_pos.trans hd
  let e := ε/(4+d)
  have e0 : 0 < e := by positivity
  let δ₀ := (d-1)/(d*(1+d))
  have δ₀0 : 0 < δ₀ := div_pos (by linarith) (by positivity)
  let δ := min δ₀ (s^2)
  have δ0 : 0 < δ := lt_min δ₀0 (by positivity)
  obtain ⟨b, b0, cyc⟩ := many_cyclic hd
  have big := fed_size d0 s0 hs δ0 e0
  have few := few_small hd (show 0 < b/3 by positivity)
  refine Rare.mono ((((big.union big.flip).union (few.union few.flip)).union (split_size d e0)).union cyc) ?_
  filter_upwards [eventually_prob d0 e0, (tendsto_natCast_atTop_atTop.const_mul_atTop δ0).eventually_gt_atTop 1] with
    n ⟨hn, hp, small'⟩ two ω bad
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  by_contra good
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt, not_le] at good bad
  obtain ⟨⟨⟨⟨b1, b2⟩, f1, f2⟩, sp⟩, cy⟩ := good
  have size {v : Fin n} (hv : Cyclic ω v) (o : δ*n ≤ #(out ω v)) (i : δ*n ≤ #(into ω v)) :
      |(#(component ω v) : ℝ)-s^2*n| ≤ ε*n := by
    have := component_size d0 s0 hs hn hp small'
      (by have := b2 (out (flip ω) v) (out_fed (cyclic_flip.2 hv)); rw [out_flip] at this; exact this i)
      (b1 _ (out_fed hv) o) (sp v)
    rwa [show (4+d)*e = ε by simp only [e]; field_simp] at this
  have sub (v : Fin n) : component ω v ⊆ out ω v ∧ component ω v ⊆ into ω v := by
    rw [component_eq]; exact ⟨inter_subset_left, inter_subset_right⟩
  -- no component is larger
  have upper : (largest ω : ℝ) ≤ (s^2+ε)*n := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨v, -, ev⟩ := exists_mem_eq_sup univ univ_nonempty fun v => #(component ω v)
    rw [largest, ev]
    rcases lt_or_ge (#(component ω v) : ℝ) (δ*n) with l | l
    · have : δ*n ≤ s^2*n := by gcongr; exact min_le_right _ _
      nlinarith
    · have hv : Cyclic ω v := cyclic_of_two (by exact_mod_cast two.trans_le l)
      have := size hv (l.trans (by exact_mod_cast card_le_card (sub v).1))
        (l.trans (by exact_mod_cast card_le_card (sub v).2))
      linarith [(abs_le.1 this).2]
  -- and one is as large
  have lower : (s^2-ε)*n ≤ largest ω := by
    classical
    obtain ⟨v, hv, h⟩ : ∃ v ∈ ({v | Cyclic ω v} : Finset (Fin n)), v ∉ small ω δ₀ ∪ small (flip ω) δ₀ := by
      by_contra no
      push Not at no
      have := (Nat.cast_le (α := ℝ)).2 ((card_le_card no).trans (card_union_le _ _))
      push_cast at this
      nlinarith
    have hv := (mem_filter.1 hv).2
    simp only [mem_union, small, mem_filter, mem_univ, true_and, cyclic_flip, hv, not_or, not_lt, out_flip] at h
    have l : δ*n ≤ δ₀*n := by gcongr; exact min_le_left _ _
    have := size hv (l.trans h.1) (l.trans h.2)
    have m : #(component ω v) ≤ largest ω := le_sup (f := fun v => #(component ω v)) (mem_univ v)
    have m : (#(component ω v) : ℝ) ≤ largest ω := by exact_mod_cast m
    linarith [(abs_le.1 this).1]
  have : |(largest ω : ℝ)/n-s^2| ≤ ε := by
    rw [show (largest ω : ℝ)/n-s^2 = (largest ω-s^2*n)/n by field_simp, abs_div, abs_of_pos n0, div_le_iff₀ n0, abs_le]
    constructor <;> linarith
  linarith

/-- **Known theorem** (Bloznelis, Götze, Jaworski, arXiv:0911.3013v1, Theorem 1). There is only one large
component: with high probability two different strong components do not both have more
than εn vertices. -/
theorem giant_only (hd : 1 < d) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n => (Bernoulli.law d n).real {ω | ∃ u v,
    v ∉ component ω u ∧ ε*n < #(component ω u) ∧ ε*n < #(component ω v)}) atTop (𝓝 0) := by
  have d0 : 0 < d := one_pos.trans hd
  obtain ⟨s, s0, hs⟩ := exists_root hd
  have big := fed_size d0 s0 hs hε (show 0 < ε/4 by positivity)
  refine Rare.mono (big.union big.flip) ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop 1] with n two ω bad
  obtain ⟨u, v, ne, hu, hv⟩ := bad
  by_contra good
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at good
  have cu : Cyclic ω u := cyclic_of_two (by exact_mod_cast two.trans_lt hu)
  have cv : Cyclic ω v := cyclic_of_two (by exact_mod_cast two.trans_lt hv)
  -- two large fed sets nearly agree, because their union is a fed set
  have key {ω : Bernoulli.Ω n} (h : ∀ X, Fed ω ∅ univ X → ε*n ≤ #X → |(#X : ℝ)-s*n| ≤ ε/4*n) {X Y : Finset (Fin n)}
      (hX : Fed ω ∅ univ X) (hY : Fed ω ∅ univ Y) (l : ε*n ≤ #Y) : (#(X \ Y) : ℝ) ≤ ε/2*n := by
    have a := (abs_le.1 (h Y hY l)).1
    have b := (abs_le.1 (h _ (hX.union hY) (l.trans (by exact_mod_cast card_le_card subset_union_right)))).2
    have c : (#(X \ Y) : ℝ)+#Y = #(X ∪ Y) := by exact_mod_cast card_sdiff_add_card X Y
    linarith
  have sub (v : Fin n) : component ω v ⊆ out ω v ∧ component ω v ⊆ into ω v := by
    rw [component_eq]; exact ⟨inter_subset_left, inter_subset_right⟩
  have o := key good.1 (out_fed cu) (out_fed cv) (hv.le.trans (by exact_mod_cast card_le_card (sub v).1))
  have i := key good.2 (out_fed (cyclic_flip.2 cu)) (out_fed (cyclic_flip.2 cv)) (by
    rw [out_flip]; exact hv.le.trans (by exact_mod_cast card_le_card (sub v).2))
  rw [out_flip, out_flip] at i
  have cover : component ω u ⊆ (out ω u \ out ω v) ∪ (into ω u \ into ω v) := fun w hw => by
    by_contra no
    simp only [mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at no
    have a := mem_out.1 (no.1 ((sub u).1 hw))
    have b := mem_into.1 (no.2 ((sub u).2 hw))
    obtain ⟨c, c'⟩ := mem_component.1 hw
    exact ne (mem_component.2 ⟨c.trans b, a.trans c'⟩)
  have := (Nat.cast_le (α := ℝ)).2 ((card_le_card cover).trans (card_union_le _ _))
  push_cast at this
  linarith

end SparseLaw.Agenda
