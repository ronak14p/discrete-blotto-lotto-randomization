import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

namespace Blotto
open Finset

def mass (p : ℕ → ℚ) (s : Finset ℕ) := ∑ x ∈ s, p x

def tailSet (s : Finset ℕ) (y : ℕ) := s.filter (y ≤ ·)

def Covers (L : ℕ) (Y E : Finset ℕ) :=
  ∀ x ∈ E, ∃ y ∈ Y, y ≤ x ∧ x < y + L

def cap (f : ℚ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => f (cap f n)

theorem mass_mono {p : ℕ → ℚ} (hp : ∀ x, 0 ≤ p x)
    {s t : Finset ℕ} (h : s ⊆ t) : mass p s ≤ mass p t :=
  sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hp x)

-- The contraction inequality is needed only at attainable subset masses.
theorem window_bound {L : ℕ} {S : Finset ℕ} {p : ℕ → ℚ}
    (F : ℚ → ℚ) (hp : ∀ x, 0 ≤ p x) (hm : Monotone F)
    (hc : ∀ A B : Finset ℕ, A ⊆ B → B ⊆ S →
      F (mass p B) - mass p B ≤ F (mass p A) - mass p A)
    (hs : ∀ y, mass p (tailSet S y) ≤ F (mass p (tailSet S (y+L))))
    (Y E : Finset ℕ) (he : E ⊆ S) (h : Covers L Y E) :
    mass p E ≤ cap F Y.card := by
  induction Y using Finset.strongInductionOn generalizing E with
  | _ Y ih =>
    by_cases hn : Y.Nonempty
    · let y := Y.min' hn
      have hy : y ∈ Y := min'_mem Y hn
      let A := tailSet E (y+L)
      let B := tailSet S (y+L)
      have hab : A ⊆ B := filter_subset_filter _ he
      have hb : B ⊆ S := filter_subset _ _
      have ha : Covers L (Y.erase y) A := by
        intro x hx
        obtain ⟨hx', hge⟩ := mem_filter.mp hx
        obtain ⟨z,hz,h₁,h₂⟩ := h x hx'
        exact ⟨z,mem_erase.mpr ⟨by omega,hz⟩,h₁,h₂⟩
      have hi := ih (Y.erase y) (erase_ssubset hy) A (hab.trans hb) ha
      have hlo : (E.filter (fun x => ¬ y+L ≤ x)) ⊆
          (tailSet S y).filter (fun x => ¬ y+L ≤ x) := by
        intro x hx
        obtain ⟨hx',hlt⟩ := mem_filter.mp hx
        obtain ⟨z,hz,hz',_⟩ := h x hx'
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨he hx', (min'_le Y z hz).trans hz'⟩,hlt⟩
      have hid : tailSet (tailSet S y) (y+L) = B := by
        ext x
        simp only [B, tailSet, mem_filter]
        constructor
        · exact fun h => ⟨h.1.1,h.2⟩
        · exact fun h => ⟨⟨h.1,by omega⟩,h.2⟩
      have split (s : Finset ℕ) : mass p (tailSet s (y+L)) +
          mass p (s.filter (fun x => ¬ y+L ≤ x)) = mass p s :=
        sum_filter_add_sum_filter_not s (y+L ≤ ·) p
      have eq := split (tailSet S y)
      rw [hid] at eq
      have step : cap F Y.card = F (cap F (Y.erase y).card) := by
        rw [← card_erase_add_one hy, cap]
      rw [step]
      have sec : mass p (tailSet S y) ≤ F (mass p B) := hs y
      have eq' := split E
      change mass p A + _ = _ at eq'
      linarith [hc A B hab hb, hm hi, mass_mono hp hlo]
    · rw [not_nonempty_iff_eq_empty.mp hn] at h ⊢
      have hem : E = ∅ := by
        ext x
        simp only [notMem_empty, iff_false]
        intro hx
        obtain ⟨z,hz,_⟩ := h x hx
        exact notMem_empty z hz
      simp [hem, mass, cap]

theorem cap_mono {F : ℚ → ℚ} (hm : Monotone F) (hz : 0 ≤ F 0) :
    Monotone (cap F) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact hz
  | succ n ih => exact hm ih

theorem rank_security {F : ℚ → ℚ} {R : ℕ → ℕ} {L : ℕ}
    (hm : Monotone F) (hz : 0 ≤ F 0) (hr : ∀ y, R y ≤ R (y+L) + 1)
    (y : ℕ) : cap F (R y) ≤ F (cap F (R (y+L))) :=
  cap_mono hm hz (hr y)

def grid (b L y : ℕ) := (b + L - y) / L

theorem grid_step (b L : ℕ) (hl : 0 < L) (y : ℕ) :
    grid b L y ≤ grid b L (y+L) + 1 := by
  unfold grid
  by_cases h : y ≤ b
  · rw [show b+L-y = b+L-(y+L)+L by omega, Nat.add_div_right _ hl]
  · rw [Nat.div_eq_of_lt (show b+L-y < L by omega)]
    exact Nat.zero_le _

theorem grid_attain (b L k : ℕ) (hl : 0 < L) (hk : k*L ≤ b) (F : ℚ → ℚ) :
    cap F (grid b L (b-k*L)) = cap F (k+1) := by
  unfold grid
  rw [show b+L-(b-k*L) = (k+1)*L by rw [Nat.add_mul, one_mul]; omega,
    Nat.mul_div_cancel _ hl]

def step (a c t : ℚ) := min 1 (c + a*t)

theorem step_mono {a : ℚ} (ha : 0 ≤ a) (c : ℚ) : Monotone (step a c) := by
  intro x y h
  exact min_le_min le_rfl (add_le_add_right (mul_le_mul_of_nonneg_left h ha) _)

theorem step_contract {a : ℚ} (ha : a ≤ 1) (c : ℚ) {x y : ℚ} (h : x ≤ y) :
    step a c y - y ≤ step a c x - x := by
  unfold step
  have hh := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h)
  rcases le_total 1 (c+a*x) with hx|hx
  · rw [min_eq_left hx]
    linarith [min_le_left (1 : ℚ) (c+a*y)]
  · rw [min_eq_right hx]
    linarith [min_le_right (1 : ℚ) (c+a*y)]

def geom (a : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => 1 + a * geom a n

theorem cap_formula {a c : ℚ} (ha : 0 ≤ a) (h : 1 ≤ c+a) (n : ℕ) :
    cap (step a c) n = min 1 (c * geom a n) := by
  induction n with
  | zero => simp [cap, geom]
  | succ n ih =>
    rw [cap, ih, step, geom]
    rcases le_total 1 (c * geom a n) with hx|hx
    · rw [min_eq_left hx, min_eq_left (by linarith : 1 ≤ c+a*1), min_eq_left]
      linarith [mul_le_mul_of_nonneg_left hx ha]
    · rw [min_eq_right hx]
      ring_nf

theorem payoff_bound {L : ℕ} {S Y E : Finset ℕ} {p : ℕ → ℚ}
    {a c : ℚ} (ha : 0 ≤ a) (hb : a ≤ 1) (h : 1 ≤ c+a)
    (hp : ∀ x, 0 ≤ p x) (ht : mass p S = 1)
    (hs : ∀ y, 1-c ≤ 1-mass p (tailSet S y) + a*mass p (tailSet S (y+L)))
    (he : E ⊆ S) (hy : Covers L Y E) :
    mass p E ≤ min 1 (c * geom a Y.card) := by
  rw [← cap_formula ha h]
  apply window_bound (step a c) hp (step_mono ha c) _ _ Y E he hy
  · exact fun _ _ hab _ => step_contract hb c (mass_mono hp hab)
  · intro y
    exact le_min ((mass_mono hp (filter_subset _ _)).trans_eq ht) (by linarith [hs y])

def Feasible (b L : ℕ) (F : ℚ → ℚ) :=
  ∃ T : ℕ → ℚ, Antitone T ∧ T 0 = 1 ∧ (∀ y, b < y → T y = 0) ∧
    ∀ y, T y ≤ F (T (y+L))

theorem grid_iff (b L : ℕ) (hl : 0 < L) {F : ℚ → ℚ}
    (hm : Monotone F) (hz : 0 ≤ F 0) (hu : ∀ x, F x ≤ 1) :
    Feasible b L F ↔ cap F (grid b L 0) = 1 := by
  constructor
  · rintro ⟨T,_,ht,hz',hs⟩
    have aux (n y : ℕ) (h : b < y+n*L) : T y ≤ cap F n := by
      induction n generalizing y with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero] at h
        exact le_of_eq (hz' y h)
      | succ n ih =>
        rw [Nat.succ_mul] at h
        exact (hs y).trans (hm (ih (y+L) (by omega)))
    have h : b < 0 + grid b L 0 * L := by
      simp only [grid, Nat.sub_zero, Nat.zero_add, Nat.add_div_right b hl,
        Nat.succ_mul]
      have he := Nat.mod_add_div b L
      rw [Nat.mul_comm L] at he
      have := Nat.mod_lt b hl
      omega
    apply le_antisymm
    · simp only [grid, Nat.sub_zero, Nat.add_div_right b hl, cap]
      exact hu _
    · exact ht ▸ aux _ 0 h
  · intro h
    refine ⟨fun y => cap F (grid b L y), ?_, h, ?_, rank_security hm hz (grid_step b L hl)⟩
    · intro x y hxy
      exact cap_mono hm hz (Nat.div_le_div_right (Nat.sub_le_sub_left hxy _))
    · intro y hy
      simp only [grid]
      rw [Nat.div_eq_of_lt (show b+L-y < L by omega), cap]

theorem full_threshold (b L : ℕ) (hl : 0 < L) {a c : ℚ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (h : 1 ≤ c+a) :
    Feasible b L (step a c) ↔ 1 ≤ c * geom a (b / L + 1) := by
  have hz : 0 ≤ step a c 0 := by simp [step, hc]
  rw [grid_iff b L hl (step_mono ha c) hz (fun _ => min_le_left _ _),
    cap_formula ha h, min_eq_left_iff]
  simp [grid, Nat.add_div_right b hl]

def ticket (N : ℕ) (a c t : ℚ) :=
  min 1 ((⌊(c+a*t)*N⌋ : ℚ) / N)

theorem ticket_mono {N : ℕ} (hn : 0 < (N : ℚ)) {a : ℚ}
    (ha : 0 ≤ a) (c : ℚ) : Monotone (ticket N a c) := by
  intro x y h
  apply min_le_min le_rfl
  apply div_le_div_of_nonneg_right _ hn.le
  apply Int.cast_le.mpr
  exact Int.floor_le_floor (mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left h ha) _) hn.le)

theorem ticket_contract {N : ℕ} (hn : 0 < (N : ℚ)) {a : ℚ}
    (ha : a ≤ 1) (c : ℚ) {x y : ℚ} (h : x ≤ y)
    (hx : ∃ i : ℤ, x*N = i) (hy : ∃ j : ℤ, y*N = j) :
    ticket N a c y - y ≤ ticket N a c x - x := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have hsub : (c+a*y)*N - j ≤ (c+a*x)*N - i := by
    rw [← hi, ← hj]
    linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h)) hn.le]
  have hf := Int.floor_le_floor hsub
  rw [Int.floor_sub_intCast, Int.floor_sub_intCast] at hf
  have hh := (Int.cast_le (R := ℚ)).mpr hf
  rw [Int.cast_sub, Int.cast_sub, ← hi, ← hj] at hh
  unfold ticket
  have dist (u v t : ℚ) : min u v - t = min (u-t) (v-t) := by
    rcases le_total u v with h1|h1
    · rw [min_eq_left h1, min_eq_left (by linarith)]
    · rw [min_eq_right h1, min_eq_right (by linarith)]
  rw [dist, dist 1]
  apply min_le_min (sub_le_sub_left h _)
  apply le_of_mul_le_mul_right _ hn
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne']
  exact hh

theorem ticket_threshold (b L : ℕ) (hl : 0 < L) {N : ℕ} (hn : 0 < (N : ℚ))
    {a c : ℚ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Feasible b L (ticket N a c) ↔ cap (ticket N a c) (b/L+1) = 1 := by
  have hz : 0 ≤ ticket N a c 0 := by
    apply le_min zero_le_one
    apply div_nonneg _ hn.le
    rw [← Int.cast_zero (R := ℚ)]
    apply Int.cast_le.mpr
    apply Int.floor_nonneg.mpr
    simpa using mul_nonneg hc hn.le
  rw [grid_iff b L hl (ticket_mono hn ha c) hz (fun _ => min_le_left _ _)]
  simp [grid, Nat.add_div_right b hl]

theorem ticket_bound {L N : ℕ} {S Y E : Finset ℕ} {p : ℕ → ℚ}
    {a c : ℚ} (hn : 0 < (N : ℚ)) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hp : ∀ x, 0 ≤ p x) (ht : mass p S = 1)
    (hi : ∀ A : Finset ℕ, A ⊆ S → ∃ i : ℤ, mass p A * N = i)
    (hs : ∀ y, 1-c ≤ 1-mass p (tailSet S y) + a*mass p (tailSet S (y+L)))
    (he : E ⊆ S) (hy : Covers L Y E) :
    mass p E ≤ cap (ticket N a c) Y.card := by
  apply window_bound (ticket N a c) hp (ticket_mono hn ha c) _ _ Y E he hy
  · intro A B hab hbs
    exact ticket_contract hn hb c (mass_mono hp hab) (hi A (hab.trans hbs)) (hi B hbs)
  · intro y
    apply le_min ((mass_mono hp (filter_subset _ _)).trans_eq ht)
    rw [le_div_iff₀ hn]
    obtain ⟨i,hi'⟩ := hi (S.filter (y ≤ ·)) (filter_subset _ _)
    rw [hi', Int.cast_le, Int.le_floor, ← hi']
    exact mul_le_mul_of_nonneg_right (by have h := hs y; unfold tailSet at h ⊢; linarith) hn.le

end Blotto

#print axioms Blotto.window_bound
#print axioms Blotto.payoff_bound
#print axioms Blotto.rank_security
#print axioms Blotto.grid_attain
#print axioms Blotto.grid_iff
#print axioms Blotto.full_threshold
#print axioms Blotto.ticket_contract
#print axioms Blotto.ticket_threshold
#print axioms Blotto.ticket_bound
