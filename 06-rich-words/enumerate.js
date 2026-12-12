// Run with node enumerate.js (or pass a smaller alphabet size).
"use strict";
const LIMIT=Number(process.argv[2] || 8);
if (!Number.isInteger(LIMIT)||LIMIT<1||LIMIT>8) throw Error("Choose 1 through 8");
const best=Array(9).fill(""),freq=Array(9).fill(0);
const w=new Int32Array(512),last=new Int32Array(12),prev=new Int32Array(512);
const len=new Int32Array(512),link=new Int32Array(512),edge=new Int32Array(512*10);
const count=Array(10).fill(0),max=Array(10).fill(0);
// Positions start at 1. Each palindrome gets the index of the prefix
// that introduced it. Node 0 is the formal root for single letters.
// edge[10*p+a] represents wrapping node p with letter a.
function rec(n,k){
 if(n>=511)throw Error("buffer exceeded");
 if(n>=max[k]){
   if(n>max[k]){freq[k]=0;best[k]=w.slice(1,n+1).join("")}
   freq[k]++;
 }
 count[k]++;if(n>max[k])max[k]=n;
 // Skip adjacent repetitions. Consider only the longest inner palindrome per letter.
 let used=1<<w[n];
 for(let p=n;p;p=link[p]){
   const j=n-len[p];if(j<=0)continue;
   const a=w[j],bit=1<<a;
   if(used&bit)continue;used|=bit;
   let key=10*p+a;if(edge[key])continue;
   let t=n+1,old=last[a];
   // A square ending at t must match its last letter halfway through.
   let square=false;
   for(let u=old;2*u>=t;u=prev[u]){
     let d=t-u,h=1;
     while(h<d&&w[t-h]==w[u-h])h++;
     if(h==d){square=true;break}
   }
   if(square)continue;
   // Find the longest proper palindromic suffix of the new node.
   let q=link[p];
   while(q&&w[n-len[q]]!=a)q=link[q];
   link[t]=edge[10*q+a];len[t]=len[p]+2;edge[key]=t;
   prev[t]=old;last[a]=t;w[t]=a;
   rec(t,k);last[a]=old;edge[key]=0;
 }
 // Introduce the only unused letter allowed by first-occurrence ordering.
 if(k<LIMIT){
   let a=k+1,t=n+1;edge[a]=t;w[t]=a;last[a]=t;prev[t]=0;len[t]=1;link[t]=0;
   rec(t,a);last[a]=0;edge[a]=0;
 }
}
rec(0,0);
for(let k=1;k<=LIMIT;k++)console.log(k,count[k],max[k],freq[k],best[k]);
