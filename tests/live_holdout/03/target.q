ipse1 question
symbol Site T
symbol Survey P @Site T
symbol Stable P @Site T
symbol Route P @Site T
symbol Plan T
symbol Notice T
symbol orchard @Site
symbol harbor @Site
given assess P @Site P A @Survey #0 A @Stable #0
given route P @Site P A @Stable #0 A @Route #0
given scan A @Survey @harbor
given old A @Stable @orchard
given send P A @Route @harbor @Notice
goal @Notice
end
