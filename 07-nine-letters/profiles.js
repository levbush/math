// Run: node profiles.js 9    (or use 8 for a small cross-check)
// Upper bound for x B y A z. Both reverse(x) and z have the form y' * tail,
// with y' equal to y or reverse(y), and * a fresh letter.
// A profile stores maximum total length for each exact overlap.
"use strict";
const N=Number(process.argv[2] || 9);
if(N!==8&&N!==9) throw Error("Choose 8 or 9");
const K=N-1, M=N===9?291:145, goal=N===9?629:291;
const profiles=new Map();
let m=0,profile=new Int16Array(150),tried=0,retained=0,visits=0;
function canonical(n,dir){
  const code=new Int8Array(10);
  let s="",k=0;
  for(let i=1;i<=n;i++){
    const a=w[dir===1?i:n+1-i];
    if(!code[a])code[a]=++k;
    s+=code[a];
  }
  return s;
}
const w=new Int32Array(512),last=new Int32Array(12),prev=new Int32Array(512);
const len=new Int32Array(512),link=new Int32Array(512),edge=new Int32Array(512*10);
function rec(n,k,h){
 if(n>M)throw Error("unexpected length");
 if(k===K){
   visits++;
   if(n>profile[h])profile[h]=n;
 }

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
   rec(t,k,h+(k===K&&n===m+1+h&&h<m&&a===w[m-h]?1:0));last[a]=old;edge[key]=0;
 }
 if(k===K)return;
 if(k===K-1){
   // Even two maximal outer words cannot beat the target for shorter y.
   if(n+2+2*M<=goal)return;
   tried++;m=n;profile.fill(0);
 }
 let a=k+1,t=n+1;edge[a]=t;w[t]=a;last[a]=t;prev[t]=0;len[t]=1;link[t]=0;
 rec(t,a,0);last[a]=0;edge[a]=0;
 if(k!==K-1)return;
 // Replace exact maxima by prefix maxima for overlaps at most i.
 for(let i=1;i<n;i++)profile[i]=Math.max(profile[i-1],profile[i]);
 if(profile[n-1]+M+n+2<=goal)return;
 retained++;
 const key=canonical(n,1),rev=canonical(n,-1);
 const other=rev===key?profile:profiles.get(rev);
 if(other){
   for(let i=0;i<n;i++){
     const upper=profile[i]+other[n-1-i]+n+2;
     if(upper>goal)throw Error(JSON.stringify({key,rev,i,upper,left:profile[i],right:other[n-1-i]}));
   }
   pairs++;
   if(key!==rev)profiles.delete(rev);
 }else profiles.set(key,profile.slice(0,n));
}
let pairs=0;
rec(0,0,0);
console.log({N,goal,tried,visits,retained,pairs,unmatched:profiles.size});
