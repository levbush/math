// Run with node slabs.js. No dependencies or numerical tolerances.
"use strict";
const total = [0,0,0,0];
// Does each index occur in some subset summing to target?
function covers(a, target) {
    let union = 0;
    function visit(i, remaining, mask) {
        if (remaining === 0) { union |= mask; return; }
        if (i === 7 || union === 127) return;
        if (a[i] <= remaining)
            visit(i+1, remaining-a[i], mask | (1<<i));
        visit(i+1, remaining, mask);
    }
    visit(0, target, 0);
    return union === 127;
}
for (let s=13; s<=28; ++s) {
    const counts = [0,0,0,0], boxes=[], volumes=[];
    function inspect() {
        counts[0]++;
        const axes=[], lengths=[], areas=[];
        function choose(i) {
            if (i===7) {
                if (covers(lengths,s) && covers(areas,s*s))
                    axes.push(lengths.slice());
                return;
            }
            for (let j=0;j<3;j++) {
                const d=boxes[i][j];
                if (j>0 && d===boxes[i][j-1]) continue;
                lengths[i]=d;
                areas[i]=volumes[i]/d;
                choose(i+1);
            }
        }
        choose(0);
        if (axes.length===0) return;
        counts[1]++;
        // Each distinct edge length must occur in at least one good axis.
        if (!boxes.every((b,i)=>b.every(d=>axes.some(x=>x[i]===d)))) return;
        counts[2]++;
        // Repeated axes are permitted. Compare sorted triples, with multiplicity.
        for (const x of axes) for (const y of axes) for (const z of axes) {
            if (boxes.every((b,i)=>[x[i],y[i],z[i]].sort((a,b)=>a-b)
                .every((d,j)=>d===b[j]))) {
                counts[3]++;
                console.log("Survivor",s,boxes,x,y,z);
                return;
            }
        }
    }
    function build(k, remaining) {
        if (k===0) { if(remaining===0) inspect(); return; }
        for (let b=k;b<=s;b+=k) for (let c=b;c<=s;c+=k) {
            const volume=k*b*c, rest=remaining-volume;
            if (rest<0 || rest>s*s*k*(k-1)/2) continue;
            boxes[k-1]=[k,b,c];
            volumes[k-1]=volume;
            build(k-1,rest);
        }
    }
    build(7,s**3);
    console.log(s,...counts);
    counts.forEach((v,i)=>total[i]+=v);
}
console.log("Total",...total);
