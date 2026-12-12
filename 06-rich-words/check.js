// Run with node check.js. Direct definition checks, no search code imported.
const w = [
    "121312141514121312141213161312141213121415141213121412131613",
    "121316171613121316131214121316131213161716131213181312131617",
    "161312131613121412131613121316171613121316131214121312141514",
    "121312141213161312131617161312131613121412131613121316171613",
    "121318131213161716131213161312141213161312131617161"
].join("");
const alphabet=new Set(w), palindromes=new Set([""]);
for(let i=0;i<w.length;i++) {
    for(let j=i+1;j<=w.length;j++) {
        const s=w.slice(i,j);
        if(w.startsWith(s,j)) throw Error("square at "+i+" of period "+s.length);
        if(s===[...s].reverse().join("")) palindromes.add(s);
    }
}
if(alphabet.size!==8 || w.length!==291 || palindromes.size!==w.length+1)
    throw Error("failed witness check");
console.log({letters:alphabet.size,length:w.length,palindromes:palindromes.size,squareFree:true});
