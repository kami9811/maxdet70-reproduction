import Std

/-! Discrete part of the one-sided Gram argument.
The list enumerates the vertices. A true edge is a negative entry.
No bound on the number of vertices is built into the proof. -/
namespace GramDeficit
variable {V : Type}

def tot (s : List V) (f : V → Int) : Int := (s.map f).sum

private theorem plus (s : List V) (f g : V → Int) :
    tot s (fun i => f i + g i) = tot s f + tot s g := by
  induction s with
  | nil => simp [tot]
  | cons i s ih => simp [tot] at *; omega

private theorem minus (s : List V) (f g : V → Int) :
    tot s (fun i => f i - g i) = tot s f - tot s g := by
  induction s with
  | nil => simp [tot]
  | cons i s ih => simp [tot] at *; omega

private theorem scale (s : List V) (c : Int) (f : V → Int) :
    tot s (fun i => c * f i) = c * tot s f := by
  induction s with
  | nil => simp [tot]
  | cons i s ih => simp [tot, Int.mul_add] at *; omega

private theorem const (s : List V) (c : Int) :
    tot s (fun _ => c) = s.length * c := by
  induction s with
  | nil => simp [tot]
  | cons i s ih => simp [tot, Int.add_mul] at *; omega

private theorem mono {s : List V} {f g : V → Int}
    (h : ∀ i ∈ s, f i ≤ g i) : tot s f ≤ tot s g := by
  induction s with
  | nil => simp [tot]
  | cons i s ih =>
    have hi := h i (by simp)
    have hs := ih (fun j hj => h j (by simp [hj]))
    simp [tot] at hs ⊢; omega

private theorem atMost {s : List V} {f : V → Int}
    (h : ∀ i ∈ s, 0 ≤ f i) {x : V} (hx : x ∈ s) : f x ≤ tot s f := by
  induction s with
  | nil => simp at hx
  | cons i s ih =>
    have hi := h i (by simp)
    have ht : ∀ j ∈ s, 0 ≤ f j := fun j hj => h j (by simp [hj])
    rcases List.mem_cons.mp hx with hxi | hxs
    · subst x
      have hh : tot s (fun _ => 0) ≤ tot s f := mono ht
      rw [const] at hh
      simp [tot] at hh ⊢; omega
    · have hh := ih ht hxs
      simp [tot] at hh ⊢; omega

private theorem swap (s t : List V) (f : V → V → Int) :
    tot s (fun i => tot t (f i)) = tot t (fun j => tot s (fun i => f i j)) := by
  induction s with
  | nil => simp [tot]; change 0 = tot t (fun _ => 0); rw [const, Int.mul_zero]
  | cons x s ih =>
    change tot t (f x) + tot s (fun i => tot t (f i)) =
      tot t (fun j => f x j + tot s (fun i => f i j))
    rw [ih, plus]

private theorem same {s : List V} {f g : V → Int}
    (h : ∀ i ∈ s, f i = g i) : tot s f = tot s g :=
  congrArg List.sum (List.map_congr_left h)

def mark (b : V → Int) (z : Int) (i : V) : Int := if b i = z then 1 else 0
def edge (E : V → V → Bool) (i j : V) : Int := if E i j then 1 else 0

private theorem maximumRow (s : List V) (b : V → Int) (E : V → V → Bool)
    (M d : Int) (hd : 0 < d) (hr : d < M)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ M)
    (hdSum : tot s (fun i => M - b i) = 2*d)
    (x : V) (row : tot s (fun j => edge E x j * b j) = M-d) :
    tot s (edge E x) = 1 ∧ ∀ j ∈ s, E x j = true → b j = M-d := by
  have l : tot s (fun j => M * edge E x j - edge E x j * b j) ≤
      tot s (fun i => M-b i) := by
    apply mono
    intro i hi
    have h := hb i hi
    unfold edge
    split <;> simp <;> omega
  rw [minus, scale, row, hdSum] at l
  have u : tot s (fun j => edge E x j * b j) ≤
      tot s (fun j => M * edge E x j) := by
    apply mono
    intro i hi
    have h := hb i hi
    unfold edge
    split <;> simp <;> omega
  rw [scale, row] at u
  have count : tot s (edge E x) = 1 := by
    have hM : 0 < M := by omega
    by_cases h : 2 ≤ tot s (edge E x)
    · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hM)
      omega
    by_cases h' : tot s (edge E x) ≤ 0
    · have := Int.mul_le_mul_of_nonneg_left h' (Int.le_of_lt hM)
      omega
    omega
  refine ⟨count, ?_⟩
  intro j hj hE
  have w := atMost (s := s) (f := fun i => edge E x i * b i) (by
    intro i hi
    have := hb i hi
    unfold edge
    split <;> simp <;> omega) hj
  have v := atMost (s := s) (f := fun i => M * edge E x i - edge E x i * b i) (by
    intro i hi
    have := hb i hi
    unfold edge
    split <;> simp <;> omega) hj
  rw [minus, scale, count, row] at v
  rw [row] at w
  simp [edge, hE] at v w
  omega

private theorem countBound (a M d q m : Int)
    (ha : 6 ≤ a) (hm : 2*M < a) (hd : 0 < d) (hr : d < M)
    (hq : 0 ≤ q) (hb : d*q ≤ 2*d)
    (hcount : a+2 ≤ m + 2*d - (d-1)*q)
    (hfeed : (2*M)*m ≤ (2*(M-d)+a*d)*q) : False := by
  have hM : 0 < M := by omega
  have hq' : q ≤ 2 := by
    apply Classical.byContradiction; intro h
    have := Int.mul_lt_mul_of_pos_left (show 2 < q by omega) hd
    omega
  have hcases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hcases with e|e|e
  · subst q
    simp at hfeed hcount
    have := Int.mul_pos (show 0 < 2*M by omega) (show 0 < m by omega)
    omega
  · subst q
    simp at hfeed hcount
    have h1 := Int.mul_lt_mul_of_pos_left (show a+2 < 2*m by omega) hM
    have h2 := Int.mul_lt_mul_of_pos_left hr (show 0 < a by omega)
    grind
  · subst q
    have h1 := Int.mul_le_mul_of_nonneg_left (show a ≤ m by omega)
      (show 0 ≤ M by omega)
    have h2 := Int.mul_pos (show 0 < a-2 by omega) (show 0 < M-d by omega)
    grind

/-- Double counting the weight received by vertices of weight M-d.
The row identity is twice the weight of negative neighbours, after Rb=ab.
Here D=2d. -/
theorem noIntermediate (s : List V) (b : V → Int) (E : V → V → Bool)
    (a M d : Int) (ha : 6 ≤ a) (hm : 2*M < a)
    (hlen : (s.length : Int) = a+2)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ M)
    (hs : ∀ i ∈ s, ∀ j ∈ s, E i j = E j i)
    (hdSum : tot s (fun i => M - b i) = 2*d)
    (row : ∀ i ∈ s, 2 * tot s (fun j => edge E i j * b j) =
      2*(M-d)+a*(M-b i))
    (hd : 0 < d) (hr : d < M) : False := by
  have hq : 0 ≤ tot s (mark b (M-d)) := by
    have h : tot s (fun _ => 0) ≤ tot s (mark b (M-d)) := by
      apply mono; intro i _; unfold mark; split <;> omega
    simpa [const] using h
  have budget : tot s (fun i => d * mark b (M-d) i) ≤ tot s (fun i => M-b i) := by
    apply mono; intro i hi
    have := hb i hi
    unfold mark; split <;> simp <;> omega
  rw [scale, hdSum] at budget
  have count : tot s (fun _ => 1) ≤
      tot s (fun i => mark b M i + (M-b i) - (d-1) * mark b (M-d) i) := by
    apply mono; intro i hi
    have := hb i hi
    unfold mark; split <;> split <;> simp <;> omega
  rw [const, hlen, Int.mul_one, minus, plus, scale, hdSum] at count
  let f := fun i j => if b i = M ∧ b j = M-d then 2*(edge E i j * b i) else 0
  have send : ∀ i ∈ s, tot s (f i) = 2*M * mark b M i := by
    intro i hi
    by_cases eq : b i = M
    · have small : tot s (fun j => edge E i j * b j) = M-d := by
        have := row i hi
        rw [eq, Int.sub_self, Int.mul_zero] at this
        omega
      obtain ⟨one, atR⟩ := maximumRow s b E M d hd hr hb hdSum i small
      calc
        tot s (f i) = tot s (fun j => 2*M*edge E i j) := by
          apply same; intro j hj
          by_cases e : E i j = true
          · simp [f, eq, atR j hj e, edge, e]
          · simp [f, edge, e]
        _ = _ := by rw [scale, one]; simp [mark, eq]
    · simp [f, eq, mark, const]
  have receive : ∀ j ∈ s, tot s (fun i => f i j) ≤
      (2*(M-d)+a*d)*mark b (M-d) j := by
    intro j hj
    by_cases eq : b j = M-d
    · calc
        tot s (fun i => f i j) ≤ tot s (fun i => 2*(edge E j i*b i)) := by
          apply mono; intro i hi
          have := hb i hi
          unfold f edge
          rw [hs i hi j hj]
          split
          · exact Int.le_refl _
          · split <;> simp <;> omega
        _ = _ := by rw [scale, row j hj]; simp [mark, eq]; grind
    · simp [f, eq, mark, const]
  have feed := mono receive
  rw [← swap s s f, same send, scale, scale] at feed
  exact countBound a M d _ _ ha hm hd hr hq budget count feed

#print axioms noIntermediate


private theorem sq (z : Int) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0 ≤ -z by omega) (show 0 ≤ -z by omega)
    grind

private theorem modSq (z : Int) : z*z%4 = 0 ∨ z*z%4 = 1 := by
  have he := Int.emod_add_mul_ediv z 2
  have hu : z % 2 = 0 ∨ z % 2 = 1 := by omega
  have h : z*z = 4*(z/2*(z/2)+z/2*(z%2)) + (z%2)*(z%2) := by
    have := congrArg (fun v : Int => v*v) he
    grind
  rcases hu with e|e <;> rw [e] at h <;> omega

private theorem constantImpossible (a M h : Int) (ha : 6 ≤ a) (hm : 0 < M)
    (hh : 0 ≤ h) (he : (a+2)*(M*M) = a*(a-h*h)) : False := by
  have h1 := Int.mul_nonneg (show 0 ≤ a by omega) (sq h)
  have mp := Int.mul_pos hm hm
  have small : M*M < a := by
    apply Classical.byContradiction
    intro hn
    have := Int.mul_le_mul_of_nonneg_left (show a ≤ M*M by omega)
      (show 0 ≤ a by omega)
    grind
  have eq : a*(a-h*h-M*M) = 2*(M*M) := by grind
  have one : a-h*h-M*M = 1 := by
    by_cases hl : a-h*h-M*M ≤ 0
    · have := Int.mul_le_mul_of_nonneg_left hl (show 0 ≤ a by omega)
      omega
    by_cases hu : 2 ≤ a-h*h-M*M
    · have := Int.mul_le_mul_of_nonneg_left hu (show 0 ≤ a by omega)
      omega
    omega
  rw [one] at eq
  have lt : h < M := by
    apply Classical.byContradiction
    intro h'
    have h2 := Int.mul_nonneg (show 0 ≤ h-M by omega) (show 0 ≤ h+M by omega)
    grind
  have h3 := Int.mul_nonneg (show 0 ≤ M-h-1 by omega) (show 0 ≤ M+h by omega)
  have h4 : M ≥ 2 := by
    by_cases hy : M=1
    · subst M; omega
    omega
  grind

private theorem limitM (a M : Int) (ha : 6 ≤ a) (hm : 0 < M)
    (bound : M*M ≤ a+2) : 2*M < a ∧ (M-1)*M < a := by
  have l : (M-1)*M < a := by
    by_cases hl : M ≤ 2
    · have : M=1 ∨ M=2 := by omega
      rcases this with e|e <;> subst M <;> omega
    grind
  by_cases hl : M ≤ 2
  · omega
  have p := Int.mul_nonneg (show 0 ≤ M-3 by omega) (show 0 ≤ M by omega)
  constructor <;> grind

private theorem weightBound (s : List V) (b : V → Int) (a M h : Int)
    (ha : 6 ≤ a) (hm : 0 < M) (hlen : (s.length : Int) = a+2)
    (he : tot s (fun i => b i * b i) = a*(a-h*h))
    (ht : a*M ≤ tot s b) : M*M ≤ a+2 := by
  have aux : tot s (fun _ => 0) ≤ tot s (fun i =>
      ((a+2)*(a+2))*(b i*b i) - (2*(a+2)*(a*M))*b i + (a*M)*(a*M)) := by
    apply mono
    intro i _
    have := sq ((a+2)*b i - a*M)
    grind
  rw [const, plus, minus, scale, scale, he, const, hlen] at aux
  have nonneg : 0 ≤ 2*(a+2)*(a*M) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega))
      (Int.mul_nonneg (by omega) (by omega))
  have v := Int.mul_le_mul_of_nonneg_left ht nonneg
  have ap : 0 < (a+2)*a := Int.mul_pos (by omega) (by omega)
  have w := Int.mul_nonneg (Int.le_of_lt ap) (Int.mul_nonneg
    (show 0 ≤ a+2 by omega) (sq h))
  apply Classical.byContradiction
  intro h'
  have := Int.mul_pos (Int.mul_pos ap (show 0 < a by omega))
    (show 0 < M*M-(a+2) by omega)
  grind

private theorem lastStep (s : List V) (b : V → Int) (a M h : Int)
    (ha : 6 ≤ a) (hmod : a%4 = 2) (hm : 0 < M) (hsmall : (M-1)*M < a)
    (hlen : (s.length : Int) = a+2) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ M)
    (he : tot s (fun i => b i * b i) = a*(a-h*h))
    (ht : tot s b = a*M) :
    h*h + M*M = a ∧ h ≠ 0 ∧ (∀ i ∈ s, b i = 0 ∨ b i = M) ∧
      tot s (mark b 0) = 2 := by
  let F := fun i => M*b i - b i*b i
  have pos : ∀ i ∈ s, 0 ≤ F i := by
    intro i hi
    have v := hb i hi
    have := Int.mul_nonneg (show 0 ≤ M-b i by omega) v.1
    unfold F; grind
  have lo : tot s (fun _ => 0) ≤ tot s F := mono pos
  rw [const, Int.mul_zero] at lo
  have hi : tot s F ≤ tot s (fun i => (M-1)*(M-b i)) := by
    apply mono; intro i hi
    have v := hb i hi
    unfold F
    by_cases e : b i = M
    · simp [e]
    have := Int.mul_nonneg (show 0 ≤ M-1-b i by omega) (show 0 ≤ M-b i by omega)
    grind
  rw [scale, minus s (fun _ => M) b, const, hlen, ht] at hi
  have eq : tot s F = a*(h*h+M*M-a) := by
    unfold F; rw [minus, scale, ht, he]; grind
  have xx : h*h+M*M=a := by
    have x : 0 ≤ h*h+M*M-a := by
      apply Classical.byContradiction; intro hx
      have := Int.mul_lt_mul_of_pos_left (show h*h+M*M-a < 0 by omega)
        (show 0 < a by omega)
      omega
    have y : h*h+M*M-a < 2 := by
      apply Classical.byContradiction; intro hy
      have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ h*h+M*M-a by omega)
        (show 0 ≤ a by omega)
      grind
    have mh := modSq h
    have mm := modSq M
    omega
  have hne : h ≠ 0 := by
    intro hy; subst h
    have := modSq M
    omega
  have zero : tot s F = 0 := by rw [eq, xx]; simp
  have dich : ∀ i ∈ s, b i = 0 ∨ b i = M := by
    intro i hi
    have atI := atMost pos hi
    rw [zero] at atI
    unfold F at atI
    have v := hb i hi
    by_cases h0 : b i = 0
    · exact Or.inl h0
    by_cases h1 : b i = M
    · exact Or.inr h1
    have := Int.mul_pos (show 0 < M-b i by omega) (show 0 < b i by omega)
    grind
  refine ⟨xx, hne, dich, ?_⟩
  have hsum : tot s (fun i => M * mark b 0 i) = tot s (fun i => M - b i) := by
    apply same; intro i hi
    rcases dich i hi with e|e
    · simp [mark, e]
    · simp [mark, e, (show M ≠ 0 by omega)]
  rw [scale, minus, const, hlen, ht] at hsum
  apply Int.eq_of_mul_eq_mul_left (show M ≠ 0 by omega)
  grind

/-- Integral profile forced by the transfer to the larger sign block.
The edge indicator encodes the negative signs in R. The eigenvector equation is Rb=ab. -/
theorem profile (s : List V) (b : V → Int) (E : V → V → Bool)
    (a M h : Int) (ha : 6 ≤ a) (hmod : a%4 = 2)
    (hlen : (s.length : Int) = a+2)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ M) (hm : 0 < M)
    (attain : ∃ i ∈ s, b i = M) (hh : 0 ≤ h)
    (hs : ∀ i ∈ s, ∀ j ∈ s, E i j = E j i)
    (eigen : ∀ i ∈ s, tot s (fun j => (1-2*edge E i j)*b j) = a*b i)
    (he : tot s (fun i => b i * b i) = a*(a-h*h)) :
    h*h + M*M = a ∧ h ≠ 0 ∧ (∀ i ∈ s, b i = 0 ∨ b i = M) ∧
      tot s (mark b 0) = 2 := by
  let W := fun i => tot s (fun j => edge E i j * b j)
  have row : ∀ i ∈ s, tot s b - 2*W i = a*b i := by
    intro i hi
    unfold W
    rw [← scale, ← minus]
    refine Eq.trans ?_ (eigen i hi)
    apply same; intros; grind
  obtain ⟨x, hx, hxM⟩ := attain
  have wx : 0 ≤ W x := by
    have v : tot s (fun _ => 0) ≤ W x := by
      apply mono; intro j hj; have := hb j hj
      unfold edge; split <;> simp <;> omega
    simpa [const] using v
  have pivot := row x hx
  rw [hxM] at pivot
  have lower : a*M ≤ tot s b := by omega
  have cap := weightBound s b a M h ha hm hlen he lower
  obtain ⟨hlim, hsmall⟩ := limitM a M ha hm cap
  have drop : tot s (fun i => M-b i) = 2*(M-W x) := by
    rw [minus, const, hlen]; grind
  have strict : 0 < M-W x := by
    have nn : ∀ i ∈ s, 0 ≤ M-b i := by
      intro i hi; have := hb i hi; omega
    apply Classical.byContradiction; intro ht
    have eq : tot s (fun _ => M*M) = tot s (fun i => b i*b i) := by
      apply same; intro i hi
      have hi' := atMost nn hi
      have hi'' := nn i hi
      have e : b i = M := by omega
      rw [e]
    rw [const, hlen, he] at eq
    exact constantImpossible a M h ha hm hh eq
  have zero : W x = 0 := by
    by_cases e : W x = 0
    · exact e
    exfalso
    apply noIntermediate s b E a M (M-W x) ha hlim hlen hb hs drop _ strict (by omega)
    intro i hi
    change 2*W i = _
    have := row i hi
    grind
  exact lastStep s b a M h ha hmod hm hsmall hlen hb he (by omega)

#print axioms profile

/-- The last square test after the Schur complement, with D the absolute
value of the scaled off-diagonal and y the nonnegative square root. -/
theorem squareGap (a D y : Int) (ha : 6 ≤ a) (hd : 0 ≤ D) (cap : D ≤ 2*a)
    (even : D%2 = 0) (hy : 0 ≤ y)
    (eq : y*y + D*D = (a*a)*(a*a)) : D = 0 := by
  have qa : 36 ≤ a*a := by
    have := Int.mul_nonneg (show 0 ≤ a-6 by omega) (show 0 ≤ a+6 by omega)
    grind
  have up := Int.mul_nonneg (show 0 ≤ 2*a-D by omega) (show 0 ≤ 2*a+D by omega)
  have lo : a*a-2 ≤ y := by
    apply Classical.byContradiction; intro h
    have := Int.mul_nonneg (show 0 ≤ a*a-3-y by omega) (show 0 ≤ a*a-3+y by omega)
    grind
  apply Classical.byContradiction; intro h
  have pos := Int.mul_pos (show 0 < D by omega) (show 0 < D by omega)
  have small : y < a*a := by
    apply Classical.byContradiction; intro h'
    have := Int.mul_nonneg (show 0 ≤ y-a*a by omega) (show 0 ≤ y+a*a by omega)
    grind
  have yCases : y=a*a-1 ∨ y=a*a-2 := by omega
  rcases yCases with h1|h2
  · have et : D*D = 2*(D/2*D) := by
      have := congrArg (fun u : Int => u*D) (show D=2*(D/2) by omega)
      grind
    have : D*D=2*(a*a)-1 := by grind
    omega
  · have hd2 : D*D = 4*(a*a)-4 := by grind
    have lt : D < 2*a := by
      by_cases e : D=2*a
      · grind
      omega
    have := Int.mul_nonneg (show 0 ≤ 2*a-1-D by omega) (show 0 ≤ 2*a-1+D by omega)
    grind
#print axioms squareGap
end GramDeficit
