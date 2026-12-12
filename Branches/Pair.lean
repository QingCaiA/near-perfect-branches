import Branches.Ratio

namespace Branches
open Near

/-- Here x is the Mersenne candidate and y is the Wagstaff candidate. -/
def Pair (R x y : Nat) := Prime x ∧ Prime y ∧ x+1 = 4*R ∧ x+2 = 3*y

private theorem lower {A R T x y : Nat} (hr : 4096 ≤ R) (ht : 1 ≤ T)
    (ha : A+1 = R*T) (hx : 2 ≤ x) (_hy : 2 ≤ y) (ox : ¬ 2 ∣ x) (er : 2 ∣ R)
    (v : Interval A (T*(R+1)) x y) : R ≤ 2*x ∧ A < (T+1)*x := by
  have ra := Nat.mul_le_mul_left R ht
  have pa : 0 < A := by omega
  have e : A*(x+1)*y < T*(R+1)*(x*y) := by
    apply Nat.lt_of_lt_of_le _ v.1
    rw [Nat.mul_assoc A]
    exact Nat.mul_lt_mul_of_pos_left (by rw [Nat.mul_add,Nat.mul_one]; omega) pa
  rw [← Nat.mul_assoc] at e
  have k := Nat.lt_of_mul_lt_mul_right e
  have z : A < (T+1)*x := by
    rw [show T*(R+1)=A+(T+1) by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm T R];omega,
      Nat.add_mul A,Nat.mul_add A,Nat.mul_one] at k
    omega
  refine ⟨?_,z⟩
  apply Nat.le_of_not_lt
  intro sm
  have h := Nat.mul_le_mul_right T (show 2*x+2 ≤ R by omega)
  have w := Nat.mul_le_mul_left x ht
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm x T] at h
  rw [Nat.add_mul,Nat.one_mul] at z
  omega

theorem pair_arithmetic {h s A x y b c : Nat}
    (hr : 4096 ≤ 2^h) (ea : A+1 = 2^h*2^s)
    (px : Prime x) (py : Prime y) (ox : ¬ 2 ∣ x) (oy : ¬ 2 ∣ y)
    (nx : x ≠ 2^h+1) (ny : y ≠ 2^h+1) (hb : 0 < b) (hc : 0 < c)
    (eq : A*(geom x b * geom y c) = 2^s*(2^h+1)*(x^b*y^c)) :
    2^s = 16*2^h ∧ b=1 ∧ c=1 ∧ (Pair (2^h) x y ∨ Pair (2^h) y x) := by
  have pt := Nat.two_pow_pos s
  have er : 2 ∣ 2^h := head_dvd (by cases h <;> simp_all)
  have ha : 0 < A := by have := Nat.mul_le_mul_left (2^h) pt; omega
  have oa : ¬2 ∣ A := by have := Nat.dvd_mul_right_of_dvd er (2^s); omega
  have v := bounds ha px.1 py.1 hb hc eq
  have lx := lower hr pt ea px.1 py.1 ox er v.1
  have ly := lower hr pt ea py.1 px.1 oy er v.1.flip
  have dvd : A ∣ x^b*y^c*(2^h+1) := by
    have d : A ∣ 2^s*(2^h+1)*(x^b*y^c) := by rw [← eq]; exact Nat.dvd_mul_right _ _
    have co : A.Coprime 2 := by
      have d2 := Nat.gcd_dvd_right A 2
      have l := Nat.le_of_dvd (by decide : 0 < 2) d2
      have p := Nat.gcd_pos_of_pos_left 2 ha
      have n : A.gcd 2 ≠ 2 := fun e => oa (e ▸ Nat.gcd_dvd_left _ _)
      unfold Nat.Coprime; omega
    rw [Nat.mul_assoc,Nat.mul_comm (2^h+1)] at d
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.gcd_pow_right_of_gcd_eq_one co) d
  have sm := smallGcd (by omega : 8 ≤ 2^h) ea dvd (by
    intro z hz dz
    obtain ⟨p,hp,dp⟩ := prime_factor hz
    have le := Nat.le_of_dvd (show 0 < z by omega) dp
    rcases hp.2 _ _ (Nat.dvd_trans dp dz) with d|d
    · rw [hp.eq_of_dvd px (prime_of_power hp d)] at le
      exact ⟨by omega,Nat.lt_of_lt_of_le lx.2 (Nat.mul_le_mul_left _ le)⟩
    rw [hp.eq_of_dvd py (prime_of_power hp d)] at le
    exact ⟨by omega,Nat.lt_of_lt_of_le ly.2 (Nat.mul_le_mul_left _ le)⟩)
  obtain ⟨B,K,co,ea',ek⟩ := Nat.exists_coprime A (2^h+1)
  have pb : 0 < B := by
    by_cases e : B=0
    · rw [e,Nat.zero_mul] at ea'; omega
    omega
  let g := A.gcd (2^h+1)
  have gd : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have db : B ∣ x^b*y^c := by
    have dd : B*g ∣ x^b*y^c*(K*g) := by rw [← ea',← ek]; exact dvd
    rw [← Nat.mul_assoc] at dd
    exact co.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_right gd dd)
  obtain ⟨i,j,eb⟩ := support px py pb db
  have f : A = g*(x^i*y^j) := by rw [← eb,Nat.mul_comm]; exact ea'
  have d := twoPart_control px py ox oy lx.1 ly.1 hr oa eq
  rcases rigid hr rfl rfl lx.1 ly.1 sm px py ox oy ea f d with e|e|⟨e,t⟩
  · rw [e] at ea v; exact False.elim (noSingle hr pt ea oy er ny v.1)
  · rw [e] at ea v; exact False.elim (noSingle hr pt ea ox er nx v.1.flip)
  rw [e] at ea v eq ha
  rcases t with e|e
  · obtain ⟨u,t,r,l⟩ := forcePair hr rfl rfl ly.1 e ea v
    exact ⟨t,r,l,.inl ⟨px,py,u,e⟩⟩
  rw [Nat.mul_right_comm] at ea
  rw [Nat.mul_right_comm 3 x y,Nat.mul_comm (geom x b),Nat.mul_comm (x^b)] at eq
  have v' := bounds (by rw [Nat.mul_right_comm]; exact ha : 0 < 3*y*x) py.1 px.1 hc hb eq
  obtain ⟨u,t,r,l⟩ := forcePair hr rfl rfl lx.1 e ea v'
  exact ⟨t,l,r,.inr ⟨py,px,u,e⟩⟩

end Branches
