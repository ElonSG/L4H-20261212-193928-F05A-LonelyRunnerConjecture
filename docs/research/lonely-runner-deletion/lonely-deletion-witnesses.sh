#!/bin/sh
set -eu

# This independent finite replay tests exactly the rational construction.
# All values stay safely in the exact-integer range of POSIX awk.
awk '
function check(m,r,a,d,k, i,x) {
    if (!(0<a && a<d && d<k*m)) {
        print "invalid time",m,r,a,d,k; exit 1
    }
    for (i=1; i<=m; i++) {
        if (i==r) continue
        x=(i*a)%d
        if (!(k<=x && k+x<=d)) {
            print "invalid residue",m,r,i,a,d,k,x; exit 1
        }
        residues++
    }
}
BEGIN {
    for (m=3; m<=300; m++) {
        for (r=1; r<m; r++) {
            if (2*r>m) {
                a=1; d=r; k=1; large++
            } else {
                k=2; small++
                if (m==2*r) {
                    d=3*r+1; boundary++
                } else {
                    d=int((2*m-2)/r)*r+1
                }
                for (a=1; a<d && (r*a)%d!=1; a++) {}
            }
            check(m,r,a,d,k)
            count++
            if (m==3 || m==4 || (m==11 && r>=5 && r<=6)) {
                printf "n=%d r=%d t=%d/%d min>=%d/%d\n",m+1,r,a,d,k,d
            }
        }
    }
    printf "verified=%d small=%d large=%d equality-boundary=%d retained-residues=%d range=m:3..300\n",count,small,large,boundary,residues
    printf "outside the paper: n=3,r=1, sole retained speed 2, maximum distance 1/2 equals 1/(n-1)\n"
}' </dev/null
