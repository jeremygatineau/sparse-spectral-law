module

public import SparseLaw.MessageLaw.Jet

@[expose] public section


/-! # Two responses to a single inserted message

The first input is the list being changed. Its own message increases
and the other one decreases. Reversing the sign of the second test
makes both coefficients in the derivative nonnegative. -/

noncomputable section
namespace SparseLaw.MessageLaw

def out (q s u : ℝ) := s / (q + u*s)

def update (q : ℝ) (hq : 0 < q) (S U : FiniteLaw) : FiniteLaw :=
  S.pair U (out q) fun _ _ hs hu => div_nonneg hs (by positivity)

def W (d : ℝ) (P : FiniteLaw) (t : ℝ) :=
  P.E (fun x => x / (1+t*x/d)^2)

def A (d q s u t : ℝ) := out q (s+t/d) u
def B (d q s u t : ℝ) := out q u (s+t/d)

/-- Absolute values of the two derivatives. -/
def a (d q s u t : ℝ) := q/(d*(q + u*(s+t/d))^2)
def b (d q s u t : ℝ) := B d q s u t ^ 2 / d

def K (d q : ℝ) (S U : FiniteLaw) (f g : ℝ → ℝ) (t : ℝ) :=
  d * S.E (fun s => U.E (fun u =>
    a d q s u t * f (A d q s u t) + b d q s u t * g (B d q s u t)))

def K₂ (d q : ℝ) (S U : FiniteLaw) (w : ℝ → ℝ) (t : ℝ) :=
  d * S.E (fun s => U.E (fun u =>
    a d q s u t ^ 2 * w (A d q s u t) + b d q s u t ^ 2 * w (B d q s u t)))

def pin (d q : ℝ) (S U : FiniteLaw) (r t : ℝ) (own : Bool) :=
  d * S.E (fun s => U.E (fun u => if own then
    a d q s u t * Loss.ind (A d q s u t ≤ r) else
    b d q s u t * Loss.ind (B d q s u t ≤ r)))

variable {d q s u t : ℝ}

lemma out_nonneg (hq : 0 < q) (hs : 0 ≤ s) (hu : 0 ≤ u) : 0 ≤ out q s u :=
  div_nonneg hs (by positivity)

lemma out_le (hq : 0 < q) (hs : 0 ≤ s) (hu : 0 ≤ u) : out q s u ≤ s/q :=
  div_le_div_of_nonneg_left hs hq (le_add_of_nonneg_right (mul_nonneg hu hs))

lemma A_nonneg (hd : 0 < d) (hq : 0 < q) (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ A d q s u t := out_nonneg hq (by positivity) hu

lemma B_nonneg (hd : 0 < d) (hq : 0 < q) (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    0 ≤ B d q s u t := out_nonneg hq hu (by positivity)

lemma B_le (hd : 0 < d) (hq : 0 < q) (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    B d q s u t ≤ u/q := out_le hq hu (by positivity)

lemma a_nonneg (hd : 0 < d) (hq : 0 < q) (s u t : ℝ) :
    0 ≤ a d q s u t := by unfold a; positivity

lemma b_nonneg (hd : 0 < d) (q s u t : ℝ) :
    0 ≤ b d q s u t := by unfold b; positivity

lemma a_le (hd : 0 < d) (hq : 0 < q) (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    a d q s u t ≤ 1/(d*q) := by
  have e : q ≤ q+u*(s+t/d) := le_add_of_nonneg_right (by positivity)
  unfold a
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le e 2) hd.le]

lemma W_nonneg (d : ℝ) (P : FiniteLaw) (t : ℝ) : 0 ≤ W d P t :=
  P.nonneg fun _ hx => div_nonneg hx (sq_nonneg _)

lemma W_le (hd : 0 < d) (P : FiniteLaw) (ht : 0 ≤ t) : W d P t ≤ P.E id :=
  P.mono fun x hx => div_le_self hx (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

end SparseLaw.MessageLaw
