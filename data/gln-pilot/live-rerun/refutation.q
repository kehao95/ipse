ipse1 question
symbol Left T
symbol Right T
symbol Zero T
symbol Disjoint T
symbol Empty T
symbol Waiting T
symbol Reply T
given left @Left
given right @Right
given characterize P @Zero @Disjoint
given eliminate P @Disjoint P @Left P @Right @Empty
given consume P P @Zero @Empty @Reply
goal P @Zero @Empty
end
