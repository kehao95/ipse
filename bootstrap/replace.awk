# Replace only the bodies of the named declarations in a temporary copy.
# Each line of the first file is a module, a theorem, and allowed rule names.
# Fail closed if the source declaration moves outside this restricted layout.
NR==FNR {
  if ($1 == mod) {
    if ($2 in rule) exit 1
    rule[$2] = ""
    for (i=3; i<=NF; i++) rule[$2] = rule[$2] " " $i
  }
  next
}
FNR==1 { print "import Bridge" }
skip && /^[[:space:]]/ { next }
skip { skip = 0 }
$1=="theorem" && ($2 in rule) {
  name=$2
  if (++seen[name] != 1) exit 1
  while (!sub(/ :=( by)?$/, "")) {
    print
    if ((getline) <= 0 || !/^  /) exit 1
  }
  print $0 " := by horos_prove" rule[name]
  skip=1
  next
}
{ print }
END {
  for (name in rule) if (seen[name] != 1) {
    print "not replaced: " name > "/dev/stderr"
    exit 1
  }
}
