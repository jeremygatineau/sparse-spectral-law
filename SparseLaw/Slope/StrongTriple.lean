module

public import SparseLaw.Slope.Triple
public import SparseLaw.Slightly.Entropy

@[expose] public section


/-! # Quantitative comparisons on the three-edge star

The determinant estimate in `triple_coercive` controls a single coordinate.
Permuting it gives linear dependence on the minimum coordinate of just one
triple. The other estimate uses the same entropy bound as the logistic flow.
-/
open Real
noncomputable section
namespace SparseLaw.Slope
open Flow

private lemma coords {a b c h k j m J : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c)
    (s : a+b+c = 1) (v : h+k+j = 0)
    (p : 2/3*b*c*h^2 ≤ J) (q : 2/3*a*c*k^2 ≤ J) (r : 2/3*a*b*j^2 ≤ J) :
    m/27*(h^2+k^2+j^2) ≤ J := by
  have bound {u w t : ℝ} (hw : m ≤ w) (ht : 1/3 ≤ t) (hu : 2/3*w*t*u^2 ≤ J) :
      2*m*u^2 ≤ 9*J := by
    linarith only [hu, mul_le_mul_of_nonneg_right
      (mul_le_mul hw ht (by norm_num) (hm.le.trans hw)) (sq_nonneg u)]
  have loss {u w t : ℝ} (e : u+w+t = 0) : m*u^2 ≤ 2*m*w^2 + 2*m*t^2 := by
    rw [show u = -(w+t) by linarith]
    linarith only [mul_le_mul_of_nonneg_left (sq_nonneg (w-t)) hm.le]
  by_cases A : 1/3 ≤ a
  · linarith only [bound hc A (u := k) (by linarith only [q]),
      bound hb A (u := j) (by linarith only [r]), loss v]
  by_cases B : 1/3 ≤ b
  · linarith only [bound hc B (u := h) (by linarith only [p]), bound ha B r,
      loss (show k+h+j = 0 by linarith only [v])]
  have C : 1/3 ≤ c := by linarith
  linarith only [bound hb C p, bound ha C q, loss (show j+h+k = 0 by linarith only [v])]

/-- The strong comparison with the Euclidean norm of all three coordinates. -/
theorem triple_strong {x y : Tri} (hx : Inside x) (hy : Inside y)
    {m : ℝ} (hm : 0 < m) (h₁ : m ≤ x.1) (h₂ : m ≤ x.2) (h₃ : m ≤ rest x) :
    m/27*((x.1-y.1)^2+(x.2-y.2)^2+(rest x-rest y)^2) ≤ triCost x y := by
  have swap (z : Tri) (hz : Inside z) : Inside (z.2,z.1) :=
    ⟨hz.2.1,hz.1,by simpa [rest,sub_sub,add_comm] using hz.2.2⟩
  have flip (z : Tri) (hz : Inside z) : Inside (rest z,z.1) :=
    ⟨hz.2.2,hz.1,by simp only [rest]; linarith [hz.2.1]⟩
  refine coords hm h₁ h₂ h₃ (by unfold rest; ring) (by unfold rest; ring) (triple_coercive hx hy) ?_ ?_
  · have e := triple_coercive (swap x hx) (swap y hy)
    simpa only [triCost, rest, sub_sub, add_comm, add_left_comm, add_assoc] using e
  · have e := triple_coercive (flip x hx) (flip y hy)
    have eq (z : Tri) : rest (rest z,z.1) = z.2 := by simp only [rest]; ring
    simpa only [triCost,eq,add_comm,add_left_comm,add_assoc] using e

private lemma star {p q r H : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (s : p+q+r=1)
    (hH : 1 ≤ H) (a : H ≤ p/r) (b : H ≤ q/r) :
    ∃ M : ℝ, Slightly.slope p ≤ M ∧ Slightly.slope q ≤ M ∧ Slightly.slope r ≤ M ∧
      log (H/2) ≤ M - Slightly.slope r ∧
      M - (p*Slightly.slope p + q*Slightly.slope q + r*Slightly.slope r) ≤ log 3 := by
  let u := max (p*(1-p)) (max (q*(1-q)) (r*(1-r)))
  have p1 : 0 < p*(1-p) := mul_pos hp (by linarith)
  have q1 : 0 < q*(1-q) := mul_pos hq (by linarith)
  have r1 : 0 < r*(1-r) := mul_pos hr (by linarith)
  have P : p*(1-p) ≤ u := le_max_left _ _
  have Q : q*(1-q) ≤ u := (le_max_left _ _).trans (le_max_right _ _)
  have R : r*(1-r) ≤ u := (le_max_right _ _).trans (le_max_right _ _)
  have u0 := p1.trans_le P
  refine ⟨log u, log_le_log p1 P, log_le_log q1 Q, log_le_log r1 R, ?_,
    Slightly.corner hp hq hr s u0 ?_ ?_ ?_⟩
  · have h0 : 0 < H := by linarith
    rw [Slightly.slope, ← log_div u0.ne' r1.ne']
    apply log_le_log (by positivity)
    rw [le_div_iff₀ r1]
    have h := mul_nonneg h0.le (sq_nonneg r)
    rcases le_total p q with e|e
    · nlinarith only [P, h, (le_div_iff₀ hr).mp a, mul_nonneg hp.le
        (show 0 ≤ 1-2*p by linarith)]
    · nlinarith only [Q, h, (le_div_iff₀ hr).mp b, mul_nonneg hq.le
        (show 0 ≤ 1-2*q by linarith)]
  all_goals unfold u; rw [max_le_iff, max_le_iff]; constructor <;> [skip; constructor] <;>
    nlinarith [sq_nonneg (1-p),sq_nonneg (1-q),sq_nonneg (1-r)]

/-- The comparison of log-odds, with an explicit additive constant. -/
theorem triple_escape {x y : Tri} (hx : Inside x) {m H : ℝ} (hm : 0 < m)
    (h₁ : m ≤ y.1) (h₂ : m ≤ y.2) (h₃ : m ≤ rest y)
    (hH : 1 ≤ H) (a : H ≤ x.1/rest x) (b : H ≤ x.2/rest x) :
    m*log (H/2) - log 3 + 2*log m ≤ triCost x y := by
  obtain ⟨M,P,Q,R,gap,ent⟩ := star hx.1 hx.2.1 hx.2.2 (by unfold rest; ring) hH a b
  have s (z : Tri) : z.1 + z.2 + rest z = 1 := by unfold rest; ring
  have low {t : ℝ} (ht : m ≤ t) (ht' : m ≤ 1-t) :
      2*log m ≤ Slightly.slope t ∧ Slightly.slope t ≤ 0 := by
    have t0 := hm.trans_le ht
    have t1 := hm.trans_le ht'
    rw [Slightly.slope, log_mul t0.ne' t1.ne']
    exact ⟨by linarith [log_le_log hm ht, log_le_log hm ht'],
      add_nonpos (log_nonpos t0.le (by linarith)) (log_nonpos t1.le (by linarith))⟩
  have L := low h₁ (by linarith [s y])
  have N := low h₂ (by linarith [s y])
  have O := low h₃ (by linarith [s y])
  have trial {p t : ℝ} (hp : 0 < p) (ht : m ≤ t)
      (l : 2*log m ≤ Slightly.slope t ∧ Slightly.slope t ≤ 0) :
      2*t*log m ≤ (t-p)*Slightly.slope t := by
    linarith only [mul_le_mul_of_nonneg_left l.1 (hm.trans_le ht).le,
      mul_nonpos_of_nonneg_of_nonpos hp.le l.2]
  unfold triCost gradCost
  linarith only [trial hx.1 h₁ L, trial hx.2.1 h₂ N, trial hx.2.2 h₃ O, ent,
    mul_le_mul_of_nonneg_left P (hm.trans_le h₁).le, mul_le_mul_of_nonneg_left Q (hm.trans_le h₂).le,
    mul_le_mul_of_nonneg_left gap hm.le, mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr R),
    congrArg (· * M) (s y), congrArg (· * log m) (s y)]

private lemma log_coord {m u v : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : 0 < v) :
    m^2 * min 1 ((log u-log v)^2) ≤ 4*(u-v)^2 := by
  have u0 := hm.trans_le hu
  by_cases h : v < m/2
  · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg m)).trans ?_
    nlinarith
  have bound {a b : ℝ} (ha : 0 < a) (hb : m/2 ≤ b) :
      a-b ≤ |u-v| → m*(log a-log b) ≤ 2*|u-v| := by
    have b0 : 0 < b := by linarith
    intro ab
    rw [← log_div ha.ne' b0.ne']
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ha b0)) hm.le).trans ?_
    apply le_of_mul_le_mul_right _ b0
    rw [mul_assoc, sub_mul, div_mul_cancel₀ _ b0.ne']
    linarith only [mul_le_mul_of_nonneg_left ab hm.le,
      mul_le_mul_of_nonneg_left hb (abs_nonneg (u-v))]
  have lo := bound hv (b := u) (by linarith) (by rw [abs_sub_comm]; exact le_abs_self _)
  have hi := bound u0 (b := v) (by linarith) (le_abs_self _)
  have a : |m*(log u-log v)| ≤ 2*|u-v| := abs_le.mpr ⟨by linarith, hi⟩
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg m)).trans ?_
  have sq := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs, mul_pow, mul_pow, sq_abs] at sq
  linarith

/-- The clipped squared log-odds difference, with no
interior restriction on the second triple. -/
theorem triple_log_odds {x y : Tri} (hx : Inside x) (hy : Inside y)
    {m : ℝ} (hm : 0 < m) (h₁ : m ≤ x.1) (h₂ : m ≤ x.2) (h₃ : m ≤ rest x) :
    m^3/216 * min 1 ((log (x.1/rest x) - log (y.1/rest y))^2) ≤ triCost x y := by
  have clip (u v : ℝ) : min 1 ((u-v)^2) ≤ 2*min 1 (u^2) + 2*min 1 (v^2) := by
    rcases le_total 1 (u^2) with a|a
    · rw [min_eq_left a]
      linarith [min_le_left (1:ℝ) ((u-v)^2), le_min zero_le_one (sq_nonneg v)]
    rw [min_eq_right a]
    rcases le_total 1 (v^2) with b|b
    · rw [min_eq_left b]
      linarith [min_le_left (1:ℝ) ((u-v)^2), sq_nonneg u]
    rw [min_eq_right b]
    linarith [min_le_right (1:ℝ) ((u-v)^2), sq_nonneg (u+v)]
  rw [log_div hx.1.ne' hx.2.2.ne', log_div hy.1.ne' hy.2.2.ne',
    show log x.1 - log (rest x) - (log y.1 - log (rest y)) =
      (log x.1-log y.1) - (log (rest x)-log (rest y)) by ring]
  refine (mul_le_mul_of_nonneg_left (clip _ _) (by positivity : 0 ≤ m^3/216)).trans ?_
  linarith only [triple_strong hx hy hm h₁ h₂ h₃,
    mul_le_mul_of_nonneg_left (log_coord hm h₁ hy.1) hm.le,
    mul_le_mul_of_nonneg_left (log_coord hm h₃ hy.2.2) hm.le,
    mul_nonneg hm.le (sq_nonneg (x.2-y.2))]

end SparseLaw.Slope
