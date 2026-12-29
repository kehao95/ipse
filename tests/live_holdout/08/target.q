ipse1 question
symbol Frame T
symbol Panel T
symbol Brace T
symbol Joint T
symbol Assembly T
symbol Report T
symbol Item T
given cut P @Frame @Panel
given brace P @Frame @Brace
given pin P @Panel P @Brace @Joint
given mount P @Joint @Assembly
given stock @Frame
given ready @Brace
given record P @Assembly @Item
goal @Item
end
