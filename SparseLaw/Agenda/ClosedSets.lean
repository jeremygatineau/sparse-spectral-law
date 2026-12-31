module

public import SparseLaw.Agenda.Local

@[expose] public section


/-! # Closed sets of the random graph

Let C and T be disjoint sets of vertices. A set X ⊆ T is *fed* by C (`Fed`) if every vertex of X has an incoming edge
from C ∪ X and no other vertex of T has one. The set of all vertices that can be reached from a vertex on a cycle has
this property with C = ∅ and T the set of all vertices.

The incoming edges of different vertices are independent. With h = 1-(1-p)^(|C|+k) (`hit`) the probability that a given
set X of size k is fed is h^k (1-h)^(|T|-k) (`fed_prob`). So there is a fed set of size k with probability at most
`bin`, the probability that a binomial variable with parameters |T| and h is k (`fed_le`). This is at most
exp(-(|T|h-k)²/(4n)) for |T| ≤ n (`bin_tail`), and exponentially small in k as soon as |T|h ≥ μk, μ > 1
(`bin_small`). -/
noncomputable section
open MeasureTheory ProbabilityTheory Finset Real
open SpectralEdge
namespace SparseLaw.Agenda

/-! ### Independent coordinates -/
section
variable {ι κ : Type*} [Fintype ι] {ν : Measure Bool} [IsProbabilityMeasure ν] {I J : Finset ι} {F G : Set (ι → Bool)}

/-- The event F depends only on the coordinates in I. -/
def Dep (I : Finset ι) (F : Set (ι → Bool)) : Prop := ∀ ⦃ω ω'⦄, (∀ i ∈ I, ω i = ω' i) → ω ∈ F → ω' ∈ F

lemma Dep.inter (h : Disjoint I J) (hF : Dep I F) (hG : Dep J G) : (Measure.pi fun _ : ι => ν).real (F ∩ G) =
    (Measure.pi fun _ : ι => ν).real F*(Measure.pi fun _ : ι => ν).real G := by
  have ind : iIndepFun (fun i (ω : ι → Bool) => ω i) (Measure.pi fun _ : ι => ν) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have r {I : Finset ι} {F : Set (ι → Bool)} (hF : Dep I F) :
      (fun (ω : ι → Bool) (i : I) => ω i) ⁻¹' ((fun (ω : ι → Bool) (i : I) => ω i) '' F) = F := by
    refine Set.Subset.antisymm (fun ω h => ?_) (Set.subset_preimage_image _ _)
    obtain ⟨ω', h', e⟩ := h
    exact hF (fun i hi => congrFun e ⟨i, hi⟩) h'
  have := (ind.indepFun_finset I J h measurable_pi_apply).measure_inter_preimage_eq_mul
    ((fun (ω : ι → Bool) (i : I) => ω i) '' F) ((fun (ω : ι → Bool) (i : J) => ω i) '' G)
    (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
  rw [r hF, r hG] at this
  simp only [measureReal_def, this, ENNReal.toReal_mul]

/-- Events that depend on disjoint sets of coordinates are independent. -/
lemma prob_forall [DecidableEq ι] {A : κ → Set (ι → Bool)} {I : κ → Finset ι} (hA : ∀ k, Dep (I k) (A k))
    (hI : ∀ k l, k ≠ l → Disjoint (I k) (I l)) (s : Finset κ) :
    (Measure.pi fun _ : ι => ν).real {ω | ∀ k ∈ s, ω ∈ A k} = ∏ k ∈ s, (Measure.pi fun _ : ι => ν).real (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have dep : Dep (s.biUnion I) {ω | ∀ k ∈ s, ω ∈ A k} := fun ω ω' e h l hl =>
      hA l (fun i hi => e i (mem_biUnion.2 ⟨l, hl, hi⟩)) (h l hl)
    rw [prod_insert hk, ← ih,
      ← (hA k).inter ((disjoint_biUnion_right _ _ _).2 fun l hl => hI k l fun e => hk (e ▸ hl)) dep]
    congr 1; ext ω; simp
end

/-! ### Fed sets -/

/-- The probability that a vertex has an incoming edge from a given set of k vertices, for the edge probability q. -/
def hit (q : ℝ) (k : ℕ) : ℝ := 1-(1-q)^k

/-- The probability that a binomial variable with parameters m and h is k. -/
def bin (m k : ℕ) (h : ℝ) : ℝ := m.choose k*(h^k*(1-h)^(m-k))

variable {d q h : ℝ} {n m k : ℕ}

lemma hit_nonneg (q0 : 0 ≤ q) (q1 : q ≤ 1) (k : ℕ) : 0 ≤ hit q k :=
  sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 q1) (sub_le_self _ q0))
lemma hit_le_one (q1 : q ≤ 1) (k : ℕ) : hit q k ≤ 1 := sub_le_self _ (pow_nonneg (sub_nonneg.2 q1) _)

/-- X is the set of the vertices of T with an incoming edge from C ∪ X. -/
def Fed (ω : Bernoulli.Ω n) (C T X : Finset (Fin n)) : Prop :=
  X ⊆ T ∧ (∀ y ∈ X, ∃ z ∈ C ∪ X, Edge ω z y) ∧ ∀ y ∈ T \ X, ∀ z ∈ C ∪ X, ¬ Edge ω z y

lemma prob_none (d : ℝ) (D : Finset (Fin n)) (y : Fin n) :
    (Bernoulli.law d n).real {ω | ∀ z ∈ D, ¬ Edge ω z y} = (1-Bernoulli.prob d n)^#D := by
  have one (z : Fin n) : (Bernoulli.law d n).real {ω | ¬ Edge ω z y} = 1-Bernoulli.prob d n := by
    rw [show {ω : Bernoulli.Ω n | ¬ Edge ω z y} = (fun ω => ω (z, y)) ⁻¹' {false} by ext ω; simp [Edge],
      ← map_measureReal_apply (measurable_pi_apply (z, y)) (measurableSet_singleton false), Bernoulli.marginal,
      measureReal_def, Bernoulli.bit_false, ENNReal.toReal_ofReal (sub_nonneg.2 (Bernoulli.prob_le d n))]
  have := prob_forall (ν := Bernoulli.bit d n) (A := fun z : Fin n => {ω | ¬ Edge ω z y}) (I := fun z => {(z, y)})
    (fun z ω ω' e h => by have := e _ (mem_singleton_self _); simpa [Edge, ← this] using h)
    (fun k l ne => by simp [ne]) D
  exact this.trans (by rw [← prod_const]; exact prod_congr rfl fun z _ => one z)

lemma prob_some (d : ℝ) (D : Finset (Fin n)) (y : Fin n) :
    (Bernoulli.law d n).real {ω | ∃ z ∈ D, Edge ω z y} = hit (Bernoulli.prob d n) #D := by
  have := probReal_compl_eq_one_sub (μ := Bernoulli.law d n) (s := {ω | ∀ z ∈ D, ¬ Edge ω z y})
    (Set.toFinite _).measurableSet
  rw [prob_none] at this
  rw [hit, ← this]; congr 1; ext ω; simp

/-- **A given set X ⊆ T is fed** with probability h^k (1-h)^(|T|-k), where k = |X| and h = `hit` of |C|+k. The incoming
edges of different vertices are independent. -/
theorem fed_prob {C T X : Finset (Fin n)} (hX : X ⊆ T) (h : Disjoint C T) : (Bernoulli.law d n).real {ω | Fed ω C T X} =
    hit (Bernoulli.prob d n) (#C+#X)^#X*(1-hit (Bernoulli.prob d n) (#C+#X))^(#T-#X) := by
  let A (y : Fin n) : Set (Bernoulli.Ω n) :=
    if y ∈ X then {ω | ∃ z ∈ C ∪ X, Edge ω z y} else {ω | ∀ z ∈ C ∪ X, ¬ Edge ω z y}
  have e : {ω : Bernoulli.Ω n | Fed ω C T X} = {ω | ∀ y ∈ T, ω ∈ A y} := by
    ext ω
    constructor
    · rintro ⟨-, a, b⟩ y hy
      by_cases c : y ∈ X
      · simp only [A, c, ite_true]; exact a y c
      · simp only [A, c, ite_false]; exact b y (mem_sdiff.2 ⟨hy, c⟩)
    · intro w
      refine ⟨hX, fun y hy => ?_, fun y hy => ?_⟩
      · have := w y (hX hy); simp only [A, hy, ite_true] at this; exact this
      · have := w y (mem_sdiff.1 hy).1; simp only [A, (mem_sdiff.1 hy).2, ite_false] at this; exact this
  have dep (y : Fin n) : Dep ((C ∪ X).image fun z => (z, y)) (A y) := by
    intro ω ω' e w
    have e (z) (hz : z ∈ C ∪ X) : Edge ω z y ↔ Edge ω' z y := by unfold Edge; rw [e _ (mem_image_of_mem _ hz)]
    by_cases c : y ∈ X
    · simp only [A, c, ite_true] at w ⊢
      obtain ⟨z, hz, w⟩ := w; exact ⟨z, hz, (e z hz).1 w⟩
    · simp only [A, c, ite_false] at w ⊢
      exact fun z hz a => w z hz ((e z hz).2 a)
  have t := prob_forall (ν := Bernoulli.bit d n) dep (fun k l ne => by
    rw [disjoint_left]; intro p a b
    obtain ⟨_, -, rfl⟩ := mem_image.1 a; obtain ⟨_, -, b⟩ := mem_image.1 b
    exact ne (congrArg Prod.snd b).symm) T
  rw [e]
  refine t.trans ?_
  have card : #(C ∪ X) = #C+#X := card_union_of_disjoint (h.mono_right hX)
  rw [← prod_sdiff hX, mul_comm, ← card_sdiff_of_subset hX, ← prod_const, ← prod_const]
  congr 1
  · refine prod_congr rfl fun y hy => ?_
    simp only [A, hy, ite_true]; rw [← card]; exact prob_some d _ y
  · refine prod_congr rfl fun y hy => ?_
    simp only [A, (mem_sdiff.1 hy).2, ite_false]; rw [← card, hit, sub_sub_cancel]; exact prob_none d _ y

/-- **There is a fed set of size k** with probability at most the expected number of such sets, which is `bin`. -/
theorem fed_le {C T : Finset (Fin n)} (h : Disjoint C T) (k : ℕ) :
    (Bernoulli.law d n).real {ω | ∃ X, #X = k ∧ Fed ω C T X} ≤ bin #T k (hit (Bernoulli.prob d n) (#C+k)) := by
  calc _ ≤ (Bernoulli.law d n).real (⋃ X ∈ powersetCard k T, {ω | Fed ω C T X}) := by
        refine measureReal_mono (fun ω w => ?_) (measure_ne_top _ _)
        obtain ⟨X, e, w⟩ := w
        exact Set.mem_biUnion (mem_coe.2 (mem_powersetCard.2 ⟨w.1, e⟩)) w
    _ ≤ ∑ X ∈ powersetCard k T, (Bernoulli.law d n).real {ω | Fed ω C T X} := measureReal_biUnion_finset_le _ _
    _ = _ := by
        rw [bin, ← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun X hX => ?_
        obtain ⟨a, b⟩ := mem_powersetCard.1 hX
        rw [fed_prob a h, b]

/-! ### Binomial probabilities -/

/-- For t > 0 the binomial probability is at most t^(-k) (1+h(t-1))^m. It is one term of the binomial formula. -/
lemma bin_tilt (h0 : 0 ≤ h) (h1 : h ≤ 1) (m k : ℕ) {t : ℝ} (ht : 0 < t) : bin m k h ≤ (t⁻¹)^k*(1+h*(t-1))^m := by
  have y0 := sub_nonneg.2 h1
  have e : 1+h*(t-1) = t*h+(1-h) := by ring
  rcases lt_or_ge m k with l | l
  · rw [bin, Nat.choose_eq_zero_of_lt l, e]; simp only [Nat.cast_zero, zero_mul]; positivity
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), e, add_pow]
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j => (t*h)^j*(1-h)^(m-j)*(m.choose j : ℝ))
    (fun j _ => by positivity) (mem_range.2 (Nat.lt_succ_of_le l)))
  rw [bin, mul_pow]; ring

/-- **A small set.** The factor μe^(1-μ) is less than one for μ > 1. -/
lemma bin_small (h0 : 0 ≤ h) (h1 : h ≤ 1) {μ : ℝ} (hμ : 1 < μ) (large : μ*k ≤ m*h) : bin m k h ≤ (μ*exp (1-μ))^k := by
  have μ0 := one_pos.trans hμ
  have t0 := inv_pos.2 μ0
  have e : 0 ≤ 1+h*(μ⁻¹-1) := by nlinarith [mul_nonneg h0 t0.le]
  refine (bin_tilt h0 h1 m k t0).trans ?_
  rw [inv_inv, mul_pow, ← exp_nat_mul]
  gcongr
  calc _ ≤ exp (h*(μ⁻¹-1))^m := by gcongr; linarith [add_one_le_exp (h*(μ⁻¹-1))]
    _ = exp (m*h*(μ⁻¹-1)) := by rw [← exp_nat_mul]; congr 1; ring
    _ ≤ _ := by
        have a : μ*k*(μ⁻¹-1) = k*(1-μ) := by field_simp
        have := mul_le_mul_of_nonpos_right large (sub_nonpos.2 (inv_le_one_of_one_le₀ hμ.le))
        exact exp_le_exp.2 (by linarith)

lemma rate_lt_one {μ : ℝ} (h : 1 < μ) : μ*exp (1-μ) < 1 := by
  have := add_one_lt_exp (sub_ne_zero.2 h.ne')
  rw [show 1-μ = -(μ-1) by ring, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]; linarith

/-- **Deviations from the mean.** -/
lemma bin_tail (h0 : 0 ≤ h) (h1 : h ≤ 1) (hn : 0 < n) (hk : k ≤ m) (hm : m ≤ n) :
    bin m k h ≤ exp (-((m*h-k)^2/(4*n))) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have k0 : (0:ℝ) ≤ k := k.cast_nonneg
  have km : (k:ℝ) ≤ m := by exact_mod_cast hk
  have mn : (m:ℝ) ≤ n := by exact_mod_cast hm
  have mh : (m:ℝ)*h ≤ m := mul_le_of_le_one_right (k0.trans km) h1
  have mh0 : 0 ≤ (m:ℝ)*h := mul_nonneg (k0.trans km) h0
  set u := (m*h-k)/n with hu
  have eu : m*h-k = u*n := by rw [hu]; field_simp
  have s1 : |-(u/2)| ≤ 1 := by
    have a : u ≤ 1 := by rw [hu, div_le_one n0]; linarith
    have b : -1 ≤ u := by rw [hu, le_div_iff₀ n0]; linarith
    rw [abs_le]; constructor <;> linarith
  have b := (abs_le.1 (abs_exp_sub_one_sub_id_le s1)).2
  have e : 0 ≤ 1+h*(exp (-(u/2))-1) := by nlinarith [mul_nonneg h0 (exp_pos (-(u/2))).le]
  refine (bin_tilt h0 h1 m k (exp_pos (-(u/2)))).trans ?_
  calc _ ≤ exp (u/2)^k*exp (h*(exp (-(u/2))-1))^m := by
        rw [← exp_neg, neg_neg]; gcongr; linarith [add_one_le_exp (h*(exp (-(u/2))-1))]
    _ = exp (k*(u/2)+m*h*(exp (-(u/2))-1)) := by rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]; congr 1; ring
    _ ≤ exp (k*(u/2)+m*h*(-(u/2)+(-(u/2))^2)) := by gcongr; linarith
    _ ≤ _ := by
        rw [exp_le_exp, eu]
        have a : (u*n)^2/(4*n) = n*u^2/4 := by field_simp
        have c : k*(u/2)+m*h*(-(u/2)+(-(u/2))^2) = -((m*h-k)*(u/2))+m*h*(u^2/4) := by ring
        rw [a, c, eu]
        nlinarith [mul_le_mul_of_nonneg_right (mh.trans mn) (sq_nonneg u)]

/-- `hit q k` is close to 1 - exp(-kq). -/
lemma hit_exp (q0 : 0 ≤ q) (q1 : q ≤ 1) (k : ℕ) : |hit q k-(1-exp (-(k*q)))| ≤ k*q^2 := by
  have a0 := sub_nonneg.2 q1
  have a1 : 1-q ≤ exp (-q) := by linarith [add_one_le_exp (-q)]
  have a2 : exp (-q) ≤ 1-q+q^2 := by
    have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := -q) (by rwa [abs_neg, abs_of_nonneg q0]))).2
    linarith
  have a3 : exp (-q) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have e (k : ℕ) : hit q k-(1-exp (-(k*q))) = exp (-q)^k-(1-q)^k := by rw [hit, ← exp_nat_mul]; ring_nf
  rw [e, abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ a0 a1 k))]
  induction k with
  | zero => simp
  | succ k ih =>
    have p1 : (1-q)^k ≤ 1 := pow_le_one₀ a0 (by linarith)
    push_cast
    have b1 := mul_le_of_le_one_right (sub_nonneg.2 (pow_le_pow_left₀ a0 a1 k)) a3
    have b2 := mul_le_mul p1 (sub_le_iff_le_add'.2 a2) (sub_nonneg.2 a1) zero_le_one
    rw [pow_succ, pow_succ]; linarith

/-- kq ≤ (1+kq)h with h = `hit q k`. -/
lemma hit_lower (q0 : 0 ≤ q) (q1 : q ≤ 1) (k : ℕ) : k*q ≤ (1+k*q)*hit q k := by
  have a : (1-q)^k*(1+k*q) ≤ 1 := by
    calc _ ≤ (1-q)^k*(1+q)^k := by
          have := one_add_mul_le_pow (a := q) (by linarith) k
          have := pow_nonneg (sub_nonneg.2 q1) k
          gcongr
      _ = (1-q^2)^k := by rw [← mul_pow]; ring_nf
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  unfold hit; linarith

end SparseLaw.Agenda
