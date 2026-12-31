module

public import SparseLaw.Slope.Insertion

@[expose] public section


/-! # Exact insertion for the radial statistic -/

noncomputable section
namespace SparseLaw.Slope
open MessageLaw

def radialJet (q : ℝ) (hq : 0 < q) (U : FiniteLaw) : Jet where
  val s := U.E (fun u => q / (q + u*s))
  slope s := U.E (fun u => -u*q / (q + u*s)^2)
  curv s := U.E (fun u => 2*u^2*q / (q + u*s)^3)
  first s hs := by
    apply U.hasDeriv (F := fun t u => q / (q + u*t))
    intro u hu
    have h := ((hasDerivAt_id' s).const_mul u).const_add q
    have hd : 0 < q + u*s := by positivity
    convert (hasDerivAt_const s q).div h hd.ne' using 1
    ring
  second s hs := by
    apply U.hasDeriv (F := fun t u => -u*q / (q + u*t)^2)
    intro u hu
    have h := ((hasDerivAt_id' s).const_mul u).const_add q
    have hd : 0 < q + u*s := by positivity
    convert (hasDerivAt_const s (-u*q)).div (h.pow 2) (pow_pos hd 2).ne' using 1
    norm_num
    field_simp

/-- The two orientations contribute equally to radial mass. -/
def fluxJet (d q : ℝ) (hd : 0 < d) (hq : 0 < q) (S U : FiniteLaw) : Jet where
  val t := 2*d*S.E (fun s => (radialJet q hq U).val (s+t/d))
  slope t := 2*d*S.E (fun s => (radialJet q hq U).slope (s+t/d) * (1/d))
  curv t := 2*d*S.E (fun s => (radialJet q hq U).curv (s+t/d) * (1/d) * (1/d))
  first t ht := by
    apply HasDerivAt.const_mul
    apply S.hasDeriv
    intro s hs
    exact ((radialJet q hq U).first (s+t/d) (by positivity)).comp t
      ((Jet.insert s d).first t ht)
  second t ht := by
    apply HasDerivAt.const_mul
    apply S.hasDeriv
    intro s hs
    exact (((radialJet q hq U).second (s+t/d) (by positivity)).comp t
      ((Jet.insert s d).first t ht)).mul_const _

lemma fluxJet_val (d q : ℝ) (hd : 0 < d) (hq : 0 < q) (S U : FiniteLaw) (t : ℝ) :
    (fluxJet d q hd hq S U).val t =
      2*d*S.E (fun s => U.E (fun u => q/(q+u*(s+t/d)))) := rfl

theorem radial_change {n : ℕ} (L : ListParams n) (P Q : FiniteLaw) {q : ℝ} (hq : 0 < q) :
    ∃ s : ℝ, ∃ hs : s ∈ Set.Icc (0:ℝ) 1,
      radial q (base L Q) (base L Q) - radial q (base L P) (base L P) =
        action Q P (fluxJet L.d q L.hd hq (rest L (P.mix Q s hs))
          (mid (base L P) (base L Q))) := by
  obtain ⟨s,hs,e⟩ := pair_change L P Q (fun x y => q/(q+y*x))
  refine ⟨s,hs,e.trans ?_⟩
  dsimp only [action]
  congr 1 <;> apply congrArg _ <;> funext t <;>
    rw [fluxJet_val] <;>
    simp only [mul_comm (_ + t / L.d) _, FiniteLaw.add] <;> ring

private lemma radial_bound {l M q : ℝ} (hl : 0 < l) (hq : l ≤ q)
    (U : FiniteLaw) (hu : U.E (fun x => x^2) ≤ M) :
    (radialJet q (hl.trans_le hq) U).Controls (fun _ => 1 + 2/l^2*M) (fun _ => 1 + 2/l^2*M) := by
  intro s hs
  have hp := hl.trans_le hq
  have hb : U.E (fun u => 1 + 2/l^2*u^2) ≤ 1 + 2/l^2*M := by
    rw [U.add (fun _ => 1) (fun u => 2/l^2*u^2), U.const, U.mul _ (fun u => u^2)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hu (by positivity)) _
  have hd (u : ℝ) (hu' : 0 ≤ u) (k : ℕ) : q*l^k ≤ (q + u*s)^(k+1) := by
    have h : q ≤ q + u*s := le_add_of_nonneg_right (by positivity)
    rw [pow_succ']
    exact mul_le_mul h (pow_le_pow_left₀ hl.le (hq.trans h) k) (by positivity) (by positivity)
  constructor
  · refine le_trans (U.abs_le ?_) hb
    intro u h
    rw [neg_mul, neg_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ u*q/(q+u*s)^2)]
    calc
      _ ≤ u/l := by
        rw [div_le_div_iff₀ (by positivity) hl, mul_assoc]
        simpa only [pow_one] using mul_le_mul_of_nonneg_left (hd u h 1) h
      _ ≤ 1 + 2/l^2*u^2 := by
        field_simp
        nlinarith [sq_nonneg (l-u)]
  · refine le_trans (U.abs_le ?_) hb
    intro u h
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*u^2*q/(q+u*s)^3)]
    apply le_add_of_nonneg_of_le zero_le_one
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd u h 2) (by positivity)

theorem fluxJet_bound {d l M : ℝ} (hd : 1 < d) (hl : 0 < l) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℝ) (hq : l ≤ q) (S U : FiniteLaw),
      U.E (fun x => x^2) ≤ M → (fluxJet d q (zero_lt_one.trans hd) (hl.trans_le hq) S U).Bound C := by
  have hd' := zero_lt_one.trans hd
  have hm := zero_lt_one.trans_le hM
  let B := 1 + 2/l^2*M
  have hb : 0 < B := by unfold B; positivity
  refine ⟨2*d*B, by positivity, ?_⟩
  intro q hq S U hu t ht
  have H := radial_bound hl hq U hu
  have scale {x : ℝ} (h : |x| ≤ B) : |x * (1/d)| ≤ B := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1/d)]
    exact (mul_le_of_le_one_right (abs_nonneg x) ((div_le_one hd').mpr hd.le)).trans h
  have avg {f : ℝ → ℝ} (h : ∀ s, 0 ≤ s → |f s| ≤ B) : |2*d*S.E f| ≤ 2*d*B := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*d)]
    exact mul_le_mul_of_nonneg_left ((S.abs_le (g := fun _ => B) h).trans_eq (S.const B))
      (by positivity)
  constructor
  · apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ 2*d*B)
      (le_add_of_nonneg_right ht))
    apply avg
    exact fun s hs => scale (H (s+t/d) (by positivity)).1
  · apply avg
    exact fun s hs => scale (scale (H (s+t/d) (by positivity)).2)

end SparseLaw.Slope
