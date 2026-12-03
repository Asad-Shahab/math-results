import BaseChecks
import ShapeProof
import Cycle
namespace F614040
theorem allGood (u : Nat) (hu : u < 936) : (goodAt u) = true := by
  apply vertexCheck (step:=12) (count:=78) _ (by decide) u hu
  intro i hi
  by_cases split : i < 39
  · by_cases split : i < 19
    · by_cases split : i < 9
      · by_cases split : i < 4
        · by_cases split : i < 2
          · by_cases split : i < 1
            · have eq : i = 0 := by omega
              subst i
              exact part0
            · have eq : i = 1 := by omega
              subst i
              exact part12
          · by_cases split : i < 3
            · have eq : i = 2 := by omega
              subst i
              exact part24
            · have eq : i = 3 := by omega
              subst i
              exact part36
        · by_cases split : i < 6
          · by_cases split : i < 5
            · have eq : i = 4 := by omega
              subst i
              exact part48
            · have eq : i = 5 := by omega
              subst i
              exact part60
          · by_cases split : i < 7
            · have eq : i = 6 := by omega
              subst i
              exact part72
            · by_cases split : i < 8
              · have eq : i = 7 := by omega
                subst i
                exact part84
              · have eq : i = 8 := by omega
                subst i
                exact part96
      · by_cases split : i < 14
        · by_cases split : i < 11
          · by_cases split : i < 10
            · have eq : i = 9 := by omega
              subst i
              exact part108
            · have eq : i = 10 := by omega
              subst i
              exact part120
          · by_cases split : i < 12
            · have eq : i = 11 := by omega
              subst i
              exact part132
            · by_cases split : i < 13
              · have eq : i = 12 := by omega
                subst i
                exact part144
              · have eq : i = 13 := by omega
                subst i
                exact part156
        · by_cases split : i < 16
          · by_cases split : i < 15
            · have eq : i = 14 := by omega
              subst i
              exact part168
            · have eq : i = 15 := by omega
              subst i
              exact part180
          · by_cases split : i < 17
            · have eq : i = 16 := by omega
              subst i
              exact part192
            · by_cases split : i < 18
              · have eq : i = 17 := by omega
                subst i
                exact part204
              · have eq : i = 18 := by omega
                subst i
                exact part216
    · by_cases split : i < 29
      · by_cases split : i < 24
        · by_cases split : i < 21
          · by_cases split : i < 20
            · have eq : i = 19 := by omega
              subst i
              exact part228
            · have eq : i = 20 := by omega
              subst i
              exact part240
          · by_cases split : i < 22
            · have eq : i = 21 := by omega
              subst i
              exact part252
            · by_cases split : i < 23
              · have eq : i = 22 := by omega
                subst i
                exact part264
              · have eq : i = 23 := by omega
                subst i
                exact part276
        · by_cases split : i < 26
          · by_cases split : i < 25
            · have eq : i = 24 := by omega
              subst i
              exact part288
            · have eq : i = 25 := by omega
              subst i
              exact part300
          · by_cases split : i < 27
            · have eq : i = 26 := by omega
              subst i
              exact part312
            · by_cases split : i < 28
              · have eq : i = 27 := by omega
                subst i
                exact part324
              · have eq : i = 28 := by omega
                subst i
                exact part336
      · by_cases split : i < 34
        · by_cases split : i < 31
          · by_cases split : i < 30
            · have eq : i = 29 := by omega
              subst i
              exact part348
            · have eq : i = 30 := by omega
              subst i
              exact part360
          · by_cases split : i < 32
            · have eq : i = 31 := by omega
              subst i
              exact part372
            · by_cases split : i < 33
              · have eq : i = 32 := by omega
                subst i
                exact part384
              · have eq : i = 33 := by omega
                subst i
                exact part396
        · by_cases split : i < 36
          · by_cases split : i < 35
            · have eq : i = 34 := by omega
              subst i
              exact part408
            · have eq : i = 35 := by omega
              subst i
              exact part420
          · by_cases split : i < 37
            · have eq : i = 36 := by omega
              subst i
              exact part432
            · by_cases split : i < 38
              · have eq : i = 37 := by omega
                subst i
                exact part444
              · have eq : i = 38 := by omega
                subst i
                exact part456
  · by_cases split : i < 58
    · by_cases split : i < 48
      · by_cases split : i < 43
        · by_cases split : i < 41
          · by_cases split : i < 40
            · have eq : i = 39 := by omega
              subst i
              exact part468
            · have eq : i = 40 := by omega
              subst i
              exact part480
          · by_cases split : i < 42
            · have eq : i = 41 := by omega
              subst i
              exact part492
            · have eq : i = 42 := by omega
              subst i
              exact part504
        · by_cases split : i < 45
          · by_cases split : i < 44
            · have eq : i = 43 := by omega
              subst i
              exact part516
            · have eq : i = 44 := by omega
              subst i
              exact part528
          · by_cases split : i < 46
            · have eq : i = 45 := by omega
              subst i
              exact part540
            · by_cases split : i < 47
              · have eq : i = 46 := by omega
                subst i
                exact part552
              · have eq : i = 47 := by omega
                subst i
                exact part564
      · by_cases split : i < 53
        · by_cases split : i < 50
          · by_cases split : i < 49
            · have eq : i = 48 := by omega
              subst i
              exact part576
            · have eq : i = 49 := by omega
              subst i
              exact part588
          · by_cases split : i < 51
            · have eq : i = 50 := by omega
              subst i
              exact part600
            · by_cases split : i < 52
              · have eq : i = 51 := by omega
                subst i
                exact part612
              · have eq : i = 52 := by omega
                subst i
                exact part624
        · by_cases split : i < 55
          · by_cases split : i < 54
            · have eq : i = 53 := by omega
              subst i
              exact part636
            · have eq : i = 54 := by omega
              subst i
              exact part648
          · by_cases split : i < 56
            · have eq : i = 55 := by omega
              subst i
              exact part660
            · by_cases split : i < 57
              · have eq : i = 56 := by omega
                subst i
                exact part672
              · have eq : i = 57 := by omega
                subst i
                exact part684
    · by_cases split : i < 68
      · by_cases split : i < 63
        · by_cases split : i < 60
          · by_cases split : i < 59
            · have eq : i = 58 := by omega
              subst i
              exact part696
            · have eq : i = 59 := by omega
              subst i
              exact part708
          · by_cases split : i < 61
            · have eq : i = 60 := by omega
              subst i
              exact part720
            · by_cases split : i < 62
              · have eq : i = 61 := by omega
                subst i
                exact part732
              · have eq : i = 62 := by omega
                subst i
                exact part744
        · by_cases split : i < 65
          · by_cases split : i < 64
            · have eq : i = 63 := by omega
              subst i
              exact part756
            · have eq : i = 64 := by omega
              subst i
              exact part768
          · by_cases split : i < 66
            · have eq : i = 65 := by omega
              subst i
              exact part780
            · by_cases split : i < 67
              · have eq : i = 66 := by omega
                subst i
                exact part792
              · have eq : i = 67 := by omega
                subst i
                exact part804
      · by_cases split : i < 73
        · by_cases split : i < 70
          · by_cases split : i < 69
            · have eq : i = 68 := by omega
              subst i
              exact part816
            · have eq : i = 69 := by omega
              subst i
              exact part828
          · by_cases split : i < 71
            · have eq : i = 70 := by omega
              subst i
              exact part840
            · by_cases split : i < 72
              · have eq : i = 71 := by omega
                subst i
                exact part852
              · have eq : i = 72 := by omega
                subst i
                exact part864
        · by_cases split : i < 75
          · by_cases split : i < 74
            · have eq : i = 73 := by omega
              subst i
              exact part876
            · have eq : i = 74 := by omega
              subst i
              exact part888
          · by_cases split : i < 76
            · have eq : i = 75 := by omega
              subst i
              exact part900
            · by_cases split : i < 77
              · have eq : i = 76 := by omega
                subst i
                exact part912
              · have eq : i = 77 := by omega
                subst i
                exact part924
end F614040
namespace F614040
theorem opposite {u v : Nat} (hu : u < 936) (huv : v ∈ nbr u) :
    reach nbr 7 u v &&& reach nbr 7 v u = 0 := by
  have x := (degreeFacts hu).2.2 _ huv
  by_cases q : u < v
  · have h := (List.all_eq_true.mp (allGood u hu)) v huv
    exact of_decide_eq_true (by simpa [q] using h)
  · have h := (List.all_eq_true.mp (allGood v x.1)) u x.2.2
    have a : v < u := by
      have ne := x.2.1
      omega
    rw [Nat.and_comm]
    exact of_decide_eq_true (by simpa [a] using h)
end F614040
