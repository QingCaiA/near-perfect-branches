import Branches.General

namespace Branches
open Near

/-- All short-quotient witnesses with three distinct prime factors, including odd inputs. -/
def Short (n d : Nat) :=
  Witness n d ∧ OmegaEq n 3 ∧ ∃ a m, n=2^a*m ∧ ¬ 2 ∣ m ∧ n/d ≤ 2^a

/-- The parameter R is twice the quotient n/d. -/
theorem classification {n d R : Nat} (hr : 4096 ≤ R) :
    (Short n d ∧ 2*(n/d)=R) ↔
    ∃ h x y, R=2^h ∧ Pair R x y ∧ n=8*R^2*(x*y) ∧ d=16*R*(x*y) := by
  constructor
  · rintro ⟨⟨w,k,a,m,e,o,hi⟩,rfl⟩
    obtain ⟨⟨j,hj⟩,u,x,y,v,em,ed⟩ := necessity w k e o (by omega) hi
    exact ⟨j+1,x,y,by rw [hj,Nat.pow_succ'],v,e.trans (by rw [u,em]),ed⟩
  rintro ⟨h,x,y,er,v,rfl,rfl⟩
  obtain ⟨w,k,r,u⟩ := construction hr er v
  exact ⟨⟨w,k,u⟩,r⟩

theorem unique_large {n d n' d' : Nat} (w : Short n d) (v : Short n' d')
    (lo : 2048 ≤ n/d) (eq : n/d = n'/d') : n=n' ∧ d=d' := by
  have h := classification (n := n) (d := d) (by omega : 4096 ≤ 2*(n/d))
  have h' := classification (n := n') (d := d') (by omega : 4096 ≤ 2*(n/d))
  obtain ⟨_,x,y,_,⟨_,_,ex,ey⟩,en,ed⟩ := h.mp ⟨w,rfl⟩
  obtain ⟨_,u,t,_,⟨_,_,eu,et⟩,en',ed'⟩ := h'.mp ⟨v,by omega⟩
  rw [show u=x by omega,show t=y by omega] at en' ed'
  exact ⟨en.trans en'.symm,ed.trans ed'.symm⟩

/-- A uniform effective bound for the entire nonsquarefree odd-part subcase. -/
theorem square_bound {n d p : Nat} (w : Short n d) (hp : Prime p) (ne : p ≠ 2)
    (sq : p^2 ∣ n) : n ≤ cap 3 2047 := by
  by_cases lo : 2048 ≤ n/d
  · obtain ⟨_,x,y,_,⟨px,py,ex,ey⟩,en,_⟩ :=
      (classification (by omega : 4096 ≤ 2*(n/d))).mp ⟨w,rfl⟩
    obtain ⟨a,m,e,o,hi⟩ := w.2.2
    have em : m=x*y := by
      have u := (necessity w.1 w.2.1 e o lo hi).2.1
      exact Nat.mul_left_cancel (Nat.two_pow_pos a)
        (e.symm.trans (en.trans (by rw [← u])))
    have np : ¬p ∣ 2^a := fun h => ne (hp.eq_of_dvd primeTwo (prime_of_power hp h))
    rw [e,em,Nat.pow_two] at sq
    have pd := (hp.2 _ _ (Nat.dvd_trans (Nat.dvd_mul_right _ _) sq)).resolve_left np
    rcases hp.2 _ _ pd with h|h
    · have ep := hp.eq_of_dvd px h
      rw [← ep,Nat.mul_left_comm] at sq
      have eqy := hp.eq_of_dvd py ((hp.2 _ _ (Nat.dvd_of_mul_dvd_mul_left
        (by have := hp.1;omega : 0 < p) sq)).resolve_left np)
      omega
    · have ep := hp.eq_of_dvd py h
      rw [Nat.mul_comm x y,← ep,Nat.mul_left_comm] at sq
      have eqx := hp.eq_of_dvd px ((hp.2 _ _ (Nat.dvd_of_mul_dvd_mul_left
        (by have := hp.1;omega : 0 < p) sq)).resolve_left np)
      omega
  exact quotient_bound 3 2047 w.1 w.2.1.1 (by omega)

def ShortFinite := ∃ N : Nat, ∀ n d, Short n d → n ≤ N

/-- Boundedness of the exponents r for which both indicated numbers are prime. -/
def PairFinite := ∃ E : Nat, ∀ r x y : Nat,
  Prime x → Prime y → x+1=2^r → 3*y=2^r+1 → r ≤ E

/-- The complementary branch retains its original quantifiers. -/
def LongFinite := ∃ N : Nat, ∀ n d a m : Nat,
  Witness n d → OmegaEq n 3 → n=2^a*m → ¬2 ∣ m → 2^a < n/d → n ≤ N

theorem short_iff : ShortFinite ↔ PairFinite := by
  constructor
  · rintro ⟨N,f⟩
    refine ⟨N+14,fun r x y px py ex ey => ?_⟩
    by_cases sm : r < 14
    · omega
    obtain ⟨h,eh⟩ := Nat.exists_eq_add_of_le (show 2 ≤ r by omega)
    have hr : 4096 ≤ 2^h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 12 ≤ h by omega)
    have p : Pair (2^h) x y := ⟨px,py,by rw [ex,eh,Nat.pow_add],by omega⟩
    obtain ⟨w,k,_,u⟩ := construction hr rfl p
    have n := f _ _ ⟨w,k,u⟩
    have lx := Nat.le_of_dvd (Nat.lt_trans w.1 w.2.1) (show x ∣ 8*(2^h)^2*(x*y) from
      Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _)
    have := Nat.lt_two_pow_self (n := r)
    omega
  rintro ⟨E,f⟩
  refine ⟨cap 3 (2047+2^E),fun n d w => quotient_bound 3 _ w.1 w.2.1.1 ?_⟩
  by_cases sm : n/d ≤ 2047
  · exact Nat.le_trans sm (Nat.le_add_right _ _)
  obtain ⟨h,x,y,er,⟨px,py,ex,ey⟩,_⟩ :=
    (classification (by omega : 4096 ≤ 2*(n/d))).mp ⟨w,rfl⟩
  have xp : x+1 = 2^(2+h) := by rw [ex,er,Nat.pow_add]
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (f (2+h) x y px py xp (by omega))
  omega

theorem renChen_three : RenChen 3 ↔ PairFinite ∧ LongFinite := by
  constructor
  · rintro ⟨N,f⟩
    exact ⟨short_iff.mp ⟨N,fun n d w => f n d w.1 w.2.1⟩,
      N,fun n d _ _ w k _ _ _ => f n d w k⟩
  rintro ⟨p,⟨L,l⟩⟩
  obtain ⟨S,s⟩ := short_iff.mpr p
  refine ⟨max L S,fun n d w k => ?_⟩
  obtain ⟨a,m,e,_,o⟩ := extract_power primeTwo (Nat.lt_trans w.1 w.2.1)
  rcases Nat.lt_or_ge (2^a) (n/d) with h|h
  · exact Nat.le_trans (l n d a m w k e o h) (Nat.le_max_left _ _)
  exact Nat.le_trans (s n d ⟨w,k,a,m,e,o,h⟩) (Nat.le_max_right _ _)

end Branches
