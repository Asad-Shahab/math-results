import HalfRows0
import HalfRows1
import HalfRows2
import HalfRows3
import HalfRows4
import HalfRows5
import HalfRows6
import HalfRows7
import HalfRows8
import HalfRows9
import HalfRows10
import HalfRows11
import HalfRows12
import ShapeProof
namespace F614040
theorem allFullHalf (u : Nat) (hu : u < 936) : fullHalf u = true := by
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
              exact halfPart0
            · have eq : i = 1 := by omega
              subst i
              exact halfPart1
          · by_cases split : i < 3
            · have eq : i = 2 := by omega
              subst i
              exact halfPart2
            · have eq : i = 3 := by omega
              subst i
              exact halfPart3
        · by_cases split : i < 6
          · by_cases split : i < 5
            · have eq : i = 4 := by omega
              subst i
              exact halfPart4
            · have eq : i = 5 := by omega
              subst i
              exact halfPart5
          · by_cases split : i < 7
            · have eq : i = 6 := by omega
              subst i
              exact halfPart6
            · by_cases split : i < 8
              · have eq : i = 7 := by omega
                subst i
                exact halfPart7
              · have eq : i = 8 := by omega
                subst i
                exact halfPart8
      · by_cases split : i < 14
        · by_cases split : i < 11
          · by_cases split : i < 10
            · have eq : i = 9 := by omega
              subst i
              exact halfPart9
            · have eq : i = 10 := by omega
              subst i
              exact halfPart10
          · by_cases split : i < 12
            · have eq : i = 11 := by omega
              subst i
              exact halfPart11
            · by_cases split : i < 13
              · have eq : i = 12 := by omega
                subst i
                exact halfPart12
              · have eq : i = 13 := by omega
                subst i
                exact halfPart13
        · by_cases split : i < 16
          · by_cases split : i < 15
            · have eq : i = 14 := by omega
              subst i
              exact halfPart14
            · have eq : i = 15 := by omega
              subst i
              exact halfPart15
          · by_cases split : i < 17
            · have eq : i = 16 := by omega
              subst i
              exact halfPart16
            · by_cases split : i < 18
              · have eq : i = 17 := by omega
                subst i
                exact halfPart17
              · have eq : i = 18 := by omega
                subst i
                exact halfPart18
    · by_cases split : i < 29
      · by_cases split : i < 24
        · by_cases split : i < 21
          · by_cases split : i < 20
            · have eq : i = 19 := by omega
              subst i
              exact halfPart19
            · have eq : i = 20 := by omega
              subst i
              exact halfPart20
          · by_cases split : i < 22
            · have eq : i = 21 := by omega
              subst i
              exact halfPart21
            · by_cases split : i < 23
              · have eq : i = 22 := by omega
                subst i
                exact halfPart22
              · have eq : i = 23 := by omega
                subst i
                exact halfPart23
        · by_cases split : i < 26
          · by_cases split : i < 25
            · have eq : i = 24 := by omega
              subst i
              exact halfPart24
            · have eq : i = 25 := by omega
              subst i
              exact halfPart25
          · by_cases split : i < 27
            · have eq : i = 26 := by omega
              subst i
              exact halfPart26
            · by_cases split : i < 28
              · have eq : i = 27 := by omega
                subst i
                exact halfPart27
              · have eq : i = 28 := by omega
                subst i
                exact halfPart28
      · by_cases split : i < 34
        · by_cases split : i < 31
          · by_cases split : i < 30
            · have eq : i = 29 := by omega
              subst i
              exact halfPart29
            · have eq : i = 30 := by omega
              subst i
              exact halfPart30
          · by_cases split : i < 32
            · have eq : i = 31 := by omega
              subst i
              exact halfPart31
            · by_cases split : i < 33
              · have eq : i = 32 := by omega
                subst i
                exact halfPart32
              · have eq : i = 33 := by omega
                subst i
                exact halfPart33
        · by_cases split : i < 36
          · by_cases split : i < 35
            · have eq : i = 34 := by omega
              subst i
              exact halfPart34
            · have eq : i = 35 := by omega
              subst i
              exact halfPart35
          · by_cases split : i < 37
            · have eq : i = 36 := by omega
              subst i
              exact halfPart36
            · by_cases split : i < 38
              · have eq : i = 37 := by omega
                subst i
                exact halfPart37
              · have eq : i = 38 := by omega
                subst i
                exact halfPart38
  · by_cases split : i < 58
    · by_cases split : i < 48
      · by_cases split : i < 43
        · by_cases split : i < 41
          · by_cases split : i < 40
            · have eq : i = 39 := by omega
              subst i
              exact halfPart39
            · have eq : i = 40 := by omega
              subst i
              exact halfPart40
          · by_cases split : i < 42
            · have eq : i = 41 := by omega
              subst i
              exact halfPart41
            · have eq : i = 42 := by omega
              subst i
              exact halfPart42
        · by_cases split : i < 45
          · by_cases split : i < 44
            · have eq : i = 43 := by omega
              subst i
              exact halfPart43
            · have eq : i = 44 := by omega
              subst i
              exact halfPart44
          · by_cases split : i < 46
            · have eq : i = 45 := by omega
              subst i
              exact halfPart45
            · by_cases split : i < 47
              · have eq : i = 46 := by omega
                subst i
                exact halfPart46
              · have eq : i = 47 := by omega
                subst i
                exact halfPart47
      · by_cases split : i < 53
        · by_cases split : i < 50
          · by_cases split : i < 49
            · have eq : i = 48 := by omega
              subst i
              exact halfPart48
            · have eq : i = 49 := by omega
              subst i
              exact halfPart49
          · by_cases split : i < 51
            · have eq : i = 50 := by omega
              subst i
              exact halfPart50
            · by_cases split : i < 52
              · have eq : i = 51 := by omega
                subst i
                exact halfPart51
              · have eq : i = 52 := by omega
                subst i
                exact halfPart52
        · by_cases split : i < 55
          · by_cases split : i < 54
            · have eq : i = 53 := by omega
              subst i
              exact halfPart53
            · have eq : i = 54 := by omega
              subst i
              exact halfPart54
          · by_cases split : i < 56
            · have eq : i = 55 := by omega
              subst i
              exact halfPart55
            · by_cases split : i < 57
              · have eq : i = 56 := by omega
                subst i
                exact halfPart56
              · have eq : i = 57 := by omega
                subst i
                exact halfPart57
    · by_cases split : i < 68
      · by_cases split : i < 63
        · by_cases split : i < 60
          · by_cases split : i < 59
            · have eq : i = 58 := by omega
              subst i
              exact halfPart58
            · have eq : i = 59 := by omega
              subst i
              exact halfPart59
          · by_cases split : i < 61
            · have eq : i = 60 := by omega
              subst i
              exact halfPart60
            · by_cases split : i < 62
              · have eq : i = 61 := by omega
                subst i
                exact halfPart61
              · have eq : i = 62 := by omega
                subst i
                exact halfPart62
        · by_cases split : i < 65
          · by_cases split : i < 64
            · have eq : i = 63 := by omega
              subst i
              exact halfPart63
            · have eq : i = 64 := by omega
              subst i
              exact halfPart64
          · by_cases split : i < 66
            · have eq : i = 65 := by omega
              subst i
              exact halfPart65
            · by_cases split : i < 67
              · have eq : i = 66 := by omega
                subst i
                exact halfPart66
              · have eq : i = 67 := by omega
                subst i
                exact halfPart67
      · by_cases split : i < 73
        · by_cases split : i < 70
          · by_cases split : i < 69
            · have eq : i = 68 := by omega
              subst i
              exact halfPart68
            · have eq : i = 69 := by omega
              subst i
              exact halfPart69
          · by_cases split : i < 71
            · have eq : i = 70 := by omega
              subst i
              exact halfPart70
            · by_cases split : i < 72
              · have eq : i = 71 := by omega
                subst i
                exact halfPart71
              · have eq : i = 72 := by omega
                subst i
                exact halfPart72
        · by_cases split : i < 75
          · by_cases split : i < 74
            · have eq : i = 73 := by omega
              subst i
              exact halfPart73
            · have eq : i = 74 := by omega
              subst i
              exact halfPart74
          · by_cases split : i < 76
            · have eq : i = 75 := by omega
              subst i
              exact halfPart75
            · by_cases split : i < 77
              · have eq : i = 76 := by omega
                subst i
                exact halfPart76
              · have eq : i = 77 := by omega
                subst i
                exact halfPart77
theorem allHalf (u d : Nat) (hu : u < 936) (hd : d=7 ∨ d=8 ∨ d=9) : checkHalves u d = true := by
  have q := (Bool.and_eq_true_iff.mp (allFullHalf u hu))
  have p := Bool.and_eq_true_iff.mp q.1
  rcases hd with rfl|rfl|rfl
  · exact p.1
  · exact p.2
  · exact q.2
#print axioms allHalf
end F614040
