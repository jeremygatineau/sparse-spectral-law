module

public import SparseLaw.Tree.Moments
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! Limits along fibres.

Let u be a family on I × K which is Cauchy in every L^p along the fibres {i} × K, at a rate ω that
vanishes along each fibre. Then u has a limit that depends on i alone, and it is approached at the
same rate (`Fibered.complete`). On each fibre the limit is the almost sure limit along one sequence
with summable gaps. The estimate in every L^p then follows from Fatou's lemma, so one limit serves
all p. With `Fibered.vanish` this also passes identities to the limit.

This removes the regularizer (I = {h}, K = {η}) and constructs derivatives from difference
quotients (K = the second point). -/
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal
noncomputable section
namespace SparseLaw.AmplitudeEdge
open Stationary Stationary.Tree

variable {I K : Type*} {l : Filter (I × K)} {l₀ : Filter I} {n : I → Filter K} {ω : I × K → ℝ}
  {d : ℝ≥0}

/-- Fibre filters n i compatible with a filter on the product and a rate that
vanishes along each fibre. -/
structure Fibered (l : Filter (I × K)) (l₀ : Filter I) (n : I → Filter K) (ω : I × K → ℝ) : Prop where
  fst : Tendsto Prod.fst l l₀
  cover : ∀ s ∈ l, ∀ᶠ i in l₀, ∀ᶠ k in n i, (i,k) ∈ s
  ne : ∀ᶠ i in l₀, (n i).NeBot
  cg : ∀ i, (n i).IsCountablyGenerated
  zero : ∀ᶠ i in l₀, Tendsto (fun k => ω (i,k)) (n i) (𝓝 0)

/-- Two points of one fibre, both near the base filter. -/
def pairs (l : Filter (I × K)) : Filter (I × K × K) :=
  comap (fun x => (x.1, x.2.1)) l ⊓ comap (fun x => (x.1, x.2.2)) l

lemma pairs_left (l : Filter (I × K)) : Tendsto (fun x : I × K × K => (x.1, x.2.1)) (pairs l) l :=
  tendsto_comap.mono_left inf_le_left

lemma pairs_right (l : Filter (I × K)) : Tendsto (fun x : I × K × K => (x.1, x.2.2)) (pairs l) l :=
  tendsto_comap.mono_left inf_le_right

lemma mem_pairs {s : Set (I × K × K)} (h : s ∈ pairs l) :
    ∃ t ∈ l, ∀ i k k', (i,k) ∈ t → (i,k') ∈ t → (i,k,k') ∈ s := by
  obtain ⟨a, ⟨A, hA, ha⟩, b, ⟨B, hB, hb⟩, rfl⟩ := mem_inf_iff.mp h
  exact ⟨A ∩ B, inter_mem hA hB, fun i k k' h h' => ⟨ha h.1, hb h'.2⟩⟩

namespace Fibered
variable (F : Fibered l l₀ n ω)
include F

/-- A property of the base point passes to the base filter. -/
lemma base {P : I → Prop} (h : ∀ᶠ x in l, P x.1) : ∀ᶠ i in l₀, P i := by
  filter_upwards [F.cover _ h, F.ne] with i hi ne
  exact hi.exists.choose_spec

/-- A family depending on the base alone is tame on the base. -/
lemma descend {v : I → Env → ℝ} {ρ : I → ℝ} (mv : ∀ i, Measurable (v i))
    (h : Tame d l (fun x => v x.1) (fun x => ρ x.1)) : Tame d l₀ v ρ := by
  refine ⟨mv, fun p => F.base (h.mem p), fun p => ?_⟩
  obtain ⟨C, hC⟩ := (h.bd p).bound
  exact IsBigO.of_bound C (F.base hC)

lemma descend_tendsto {c : I → ℝ} {a : ℝ} (h : Tendsto (fun x : I × K => c x.1) l (𝓝 a)) :
    Tendsto c l₀ (𝓝 a) := fun _ hs => F.base (h hs)

/-- A base family of the size of the fibre rate vanishes. -/
lemma vanish {v : I → Env → ℝ} (h : Tame d l (fun x => v x.1) ω) :
    ∀ᶠ i in l₀, v i =ᵐ[poisson d] 0 := by
  obtain ⟨C, hC⟩ := (h.bd 1).bound
  filter_upwards [F.cover _ hC, F.cover _ (h.mem 1), F.ne, F.zero] with i hi hm ne hz
  have m : MemLp (v i) (1:ℕ) (poisson d) := hm.exists.choose_spec
  refine (lpNorm_eq_zero m (by simp)).mp (le_antisymm ?_ lpNorm_nonneg)
  refine ge_of_tendsto (x := n i) (f := fun k => C * ‖ω (i,k)‖) (by simpa using hz.norm.const_mul C) ?_
  filter_upwards [hi] with k hk
  exact (le_abs_self _).trans hk

/-- The same for numbers. -/
lemma vanish_const {c : I → ℝ} (h : (fun x : I × K => c x.1) =O[l] ω) : ∀ᶠ i in l₀, c i = 0 :=
  (F.vanish (d := 1) (v := fun i _ => c i) (Tame.const h)).mono fun _ e => e.exists.choose_spec

omit F in
/-- Fatou's lemma for a sequence with bounds B j. -/
private lemma fatou {f : ℕ → Env → ℝ} {g : Env → ℝ} {p : ℕ} {B : ℕ → ℝ} {b : ℝ}
    (hf : ∀ j, MemLp (f j) p (poisson d)) (hB : ∀ j, lpNorm (f j) p (poisson d) ≤ B j)
    (tB : Tendsto B atTop (𝓝 b)) (hg : ∀ᵐ w ∂poisson d, Tendsto (fun j => f j w) atTop (𝓝 (g w))) :
    MemLp g p (poisson d) ∧ lpNorm g p (poisson d) ≤ b := by
  have mg : AEStronglyMeasurable g (poisson d) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hf j).aestronglyMeasurable) hg
  have b0 : 0 ≤ b := ge_of_tendsto' tB fun j => lpNorm_nonneg.trans (hB j)
  have L : eLpNorm g p (poisson d) ≤ ENNReal.ofReal b := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun j => (hf j).aestronglyMeasurable) g mg hg).trans ?_
    rw [← (ENNReal.tendsto_ofReal tB).liminf_eq]
    refine liminf_le_liminf (.of_forall fun j => ?_)
    rw [← ofReal_lpNorm (hf j)]
    exact ENNReal.ofReal_le_ofReal (hB j)
  exact ⟨L.trans_lt ENNReal.ofReal_lt_top, (ENNReal.toReal_mono ENNReal.ofReal_ne_top L).trans_eq
    (ENNReal.toReal_ofReal b0)⟩

/-- A family that is Cauchy along the fibres has a limit on each fibre. -/
theorem complete {u : I × K → Env → ℝ} (mu : ∀ x, Measurable (u x))
    (h : Tame d (pairs l) (fun x w => u (x.1, x.2.2) w - u (x.1, x.2.1) w)
      (fun x => |ω (x.1, x.2.1)| + |ω (x.1, x.2.2)|)) :
    ∃ v : I → Env → ℝ, (∀ i, Measurable (v i)) ∧ Tame d l (fun x w => v x.1 w - u x w) ω := by
  have data (p : ℕ) : ∃ s ∈ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ i k k', (i,k) ∈ s → (i,k') ∈ s →
      MemLp (fun w => u (i,k') w - u (i,k) w) p (poisson d) ∧
      lpNorm (fun w => u (i,k') w - u (i,k) w) p (poisson d) ≤ C * (|ω (i,k)| + |ω (i,k')|) := by
    obtain ⟨C, C0, hC⟩ := (h.bd p).exists_nonneg
    obtain ⟨s, hs, H⟩ := mem_pairs ((h.mem p).and hC.bound)
    refine ⟨s, hs, C, C0, fun i k k' a b => ⟨(H i k k' a b).1, ?_⟩⟩
    have := (H i k k' a b).2
    rwa [Real.norm_of_nonneg lpNorm_nonneg, Real.norm_of_nonneg (by positivity)] at this
  obtain ⟨s, hs, C, C0, hC⟩ := data 1
  -- one sequence on each fibre, with gaps 2C/2^j
  have ex (i : I) : ∃ v : Env → ℝ, Measurable v ∧ ((n i).NeBot → (∀ᶠ k in n i, (i,k) ∈ s) →
      Tendsto (fun k => ω (i,k)) (n i) (𝓝 0) → ∃ k : ℕ → K, Tendsto k atTop (n i) ∧
      ∀ᵐ w ∂poisson d, Tendsto (fun j => u (i,k j) w) atTop (𝓝 (v w))) := by
    by_cases c : (n i).NeBot ∧ (∀ᶠ k in n i, (i,k) ∈ s) ∧ Tendsto (fun k => ω (i,k)) (n i) (𝓝 0)
    swap
    · exact ⟨0, measurable_const, fun a b e => absurd ⟨a,b,e⟩ c⟩
    obtain ⟨ne, hk, hz⟩ := c
    have := F.cg i
    obtain ⟨κ, tκ⟩ := exists_seq_tendsto (n i)
    obtain ⟨φ, mφ, hφ⟩ := extraction_forall_of_eventually (P := fun j m => (i, κ m) ∈ s ∧
      |ω (i, κ m)| < (1/2)^j) fun j => tκ.eventually (hk.and
        ((by simpa using hz.abs : Tendsto (fun k => |ω (i,k)|) (n i) (𝓝 0)).eventually
          (gt_mem_nhds (by positivity))))
    let B : ℕ → ℝ := fun j => (2*C+1) * (1/2)^j
    have sB : Summable B := summable_geometric_two.mul_left _
    have gap (N a b : ℕ) (ha : N ≤ a) (hb : N ≤ b) :
        eLpNorm (u (i, κ (φ a)) - u (i, κ (φ b))) (1:ℕ) (poisson d) < ENNReal.ofReal (B N) := by
      obtain ⟨m, e⟩ := hC i _ _ (hφ b).1 (hφ a).1
      refine (ENNReal.lt_ofReal_iff_toReal_lt m.eLpNorm_ne_top).mpr (e.trans_lt ?_)
      have small {c : ℕ} (hc : N ≤ c) : |ω (i, κ (φ c))| ≤ (1/2)^N :=
        (hφ c).2.le.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)
      have := mul_le_mul_of_nonneg_left (add_le_add (small hb) (small ha)) C0
      have : (0:ℝ) < (1/2)^N := by positivity
      simp only [B]; linarith
    obtain ⟨v, mv, hv⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
      (fun j => (mu (i, κ (φ j))).aestronglyMeasurable) (Lp.ae_tendsto_of_cauchy_eLpNorm
        (fun j => (mu _).aestronglyMeasurable) (by simp)
        (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) sB]
            exact ENNReal.ofReal_ne_top) gap)
    exact ⟨v, mv.measurable, fun _ _ _ => ⟨_, tκ.comp mφ.tendsto_atTop, hv⟩⟩
  choose v mv hv using ex
  have key (p : ℕ) : ∃ C : ℝ, ∀ᶠ x in l, MemLp (fun w => v x.1 w - u x w) p (poisson d) ∧
      lpNorm (fun w => v x.1 w - u x w) p (poisson d) ≤ C * |ω x| := by
    obtain ⟨t, ht, C', -, hC'⟩ := data p
    refine ⟨C', ?_⟩
    filter_upwards [ht, F.fst.eventually ((F.cover s hs).and ((F.cover t ht).and (F.ne.and F.zero)))]
      with ⟨i, k⟩ hx ⟨a, b, ne, hz⟩
    obtain ⟨k', tk', lim⟩ := hv i ne a hz
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tk'.eventually b)
    have shift := tendsto_add_atTop_nat N
    refine fatou (f := fun j w => u (i, k' (j+N)) w - u (i,k) w)
      (B := fun j => C' * (|ω (i,k)| + |ω (i, k' (j+N))|))
      (fun j => (hC' i _ _ hx (hN _ (by omega))).1) (fun j => (hC' i _ _ hx (hN _ (by omega))).2) ?_ ?_
    · simpa using (((hz.comp (tk'.comp shift)).abs).const_add |ω (i,k)|).const_mul C'
    · filter_upwards [lim] with w hw
      exact (hw.comp shift).sub_const _
  refine ⟨v, mv, fun x => (mv _).sub (mu _), fun p => ?_, fun p => ?_⟩ <;> obtain ⟨C', hC'⟩ := key p
  · exact hC'.mono fun _ h => h.1
  · refine IsBigO.of_bound C' (hC'.mono fun x h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg lpNorm_nonneg]
    exact h.2

/-- The same for numbers. -/
lemma complete_const {D : I × K → ℝ} (h : (fun x : I × K × K => D (x.1, x.2.2) - D (x.1, x.2.1))
      =O[pairs l] (fun x => |ω (x.1, x.2.1)| + |ω (x.1, x.2.2)|)) :
    ∃ δ : I → ℝ, (fun x => δ x.1 - D x) =O[l] ω := by
  obtain ⟨Δ, -, hΔ⟩ := F.complete (d := 1) (u := fun x _ => D x) (fun _ => measurable_const)
    (Tame.const h)
  refine ⟨fun i => ∫ w, Δ i w ∂poisson 1, hΔ.integral.congr' ?_ .rfl⟩
  filter_upwards [hΔ.integrable] with x hx
  have hi : Integrable (Δ x.1) (poisson 1) :=
    (hx.add (integrable_const (D x))).congr (.of_forall fun w => by simp)
  rw [integral_sub hi (integrable_const _)]
  simp

end Fibered
end SparseLaw.AmplitudeEdge
