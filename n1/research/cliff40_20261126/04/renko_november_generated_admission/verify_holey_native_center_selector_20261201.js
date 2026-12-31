"use strict";
const fail=(s)=>{throw Error(s)}, eq=(a,b,s)=>{if(a!==b)fail(s+" "+a+" != "+b)};
const mod=(a,n)=>((a%n)+n)%n;
function* sites(n,d){if(d===0){yield [];return;}for(let x=0;x<n;x++)for(const y of sites(n,d-1))yield [x,...y]}
const ekey=(x,i)=>x.join(",")+";"+i;
const step=(x,i,n,d=1)=>x.map((a,j)=>i===j?mod(a+d,n):a);
const tog=(S,k)=>S.has(k)?S.delete(k):S.add(k);
const faceEd=(x,i,j,n)=>[[x,i],[step(x,i,n),j],[step(x,j,n),i],[x,j]];
const setEq=(A,B,s)=>{eq(A.size,B.size,s);for(const a of A)if(!B.has(a))fail(s)};
let seed=2468;function rnd(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>8)%n}
let projection=0;
for(const n of [3,4,5])for(let a=0;a<160;a++){
 let B=new Set(),C=new Set();
 for(let k=0;k<60;k++){
  let x=Array.from({length:4},()=>rnd(n)),i=rnd(4),j=rnd(4);if(i===j)continue;if(i>j)[i,j]=[j,i];
  for(const [y,l] of faceEd(x,i,j,n))if(l<2)tog(B,ekey(y.slice(0,2),l));
  if(i===0&&j===1)for(const [y,l] of faceEd(x.slice(0,2),i,j,n))tog(C,ekey(y,l));
 }
 setEq(B,C,"chain projection");projection++;
}
let fill=0;
for(const [n,R,B] of [[12,4,1],[20,8,2],[30,16,3],[48,30,3]]){
 let D=new Set(),comp=new Set(),r=new Set(),b1=new Set(),b2=new Set();
 for(const x of sites(n,2)){
  const inD=x[0]<R&&x[1]<R;
  (inD?D:comp).add(x.join(","));
  for(const [y,i] of faceEd(x,0,1,n))tog(inD?b1:b2,ekey(y,i));
 }
 for(let i=0;i<R;i++)for(const [x,j] of [[[i,0],0],[[i,R],0],[[0,i],1],[[R,i],1]])tog(r,ekey(x,j));
 setEq(b1,r,"disk");setEq(b2,r,"complement");
 eq(D.size,R*R,"disk size");
 if(comp.size<D.size)fail("period");
 // actual original ring centers step B, complete periodic max balls.
 let centers=[];for(let i=0;i<R;i+=B)centers.push([i,0],[R,i],[R-i,R],[0,R-i]);
 eq(centers.length,4*Math.ceil(R/B),"ring cover cardinal");
 const dist=(x,y)=>Math.max(...x.map((v,j)=>Math.min(mod(v-y[j],n),mod(y[j]-v,n))));
 for(let i=0;i<=R;i++)for(const x of [[i,0],[R,i],[i,R],[0,i]])if(!centers.some(y=>dist(x,y)<=B))fail("ring cover");
 let seen=new Set([0]);for(let k=0;k<centers.length;k++)for(let i=0;i<centers.length;i++)if([...seen].some(j=>dist(centers[i],centers[j])<=2*B+1))seen.add(i);
 eq(seen.size,centers.length,"connected balls");fill++;
}
// Exact Abelian SU2 phase units pi/M^2: no floating point trig.
// A unit central sign is M^2 mod 2M^2, adjoint kernel mod M^2.
let annulus=0,localEdges=0,localFaces=0,globalFaces=0;
for(const [R,h] of [[6,0],[10,1],[14,2],[20,3],[23,4],[30,6]]){
 const M=R-2*h-4,n=4*(R+h+M+4),H=M*M,Q=2*H;
 const inI=(x,y)=>x>=h+2&&x<=R-h-3&&y>=h+2&&y<=R-h-3;
 const inE=(x,y)=>x>=R+h+2&&x<=R+h+M+1&&y>=h+2&&y<=R-h-3;
 const f=(x,y)=>inI(x,y)?1:inE(x,y)?-1:0;
 let A=Array.from({length:n},()=>Array(n).fill(0));
 for(let y=0;y<n;y++){
  let s=0;for(let x=0;x<n;x++){A[x][y]=s;s+=f(x,y)}eq(s,0,"periodic row sum")
 }
 const phase=(x,i)=>i===1?A[x[0]][x[1]]:0;
 const face=(x)=>mod(phase(x,0)+phase(step(x,0,n),1)-phase(step(x,1,n),0)-phase(x,1),Q);
 let Y=new Set(),ring=[];const enc=x=>x.join(","),dec=k=>k.split(",").map(Number);
 for(let i=0;i<=R;i++)ring.push([i,0],[i,R],[0,i],[R,i]);
 for(const a of ring)for(let i=-h;i<=h;i++)for(let j=-h;j<=h;j++)Y.add(enc([mod(a[0]+i,n),mod(a[1]+j,n)]));
 for(const x of sites(n,2)){
  eq(face(x),mod(f(...x),Q),"exact curvature");globalFaces++;
  if([x,step(x,0,n),step(x,1,n),step(step(x,0,n),1,n)].some(y=>Y.has(enc(y)))){eq(face(x),0,"all touching faces");localFaces++}
 }
 let pot=new Map(),queue=[];
 for(const root of Y){
  if(pot.has(root))continue;pot.set(root,0);queue=[root];
  for(let k=0;k<queue.length;k++){
   const x=dec(queue[k]),qx=pot.get(queue[k]);
   for(let i=0;i<2;i++)for(const d of [-1,1]){
    const y=step(x,i,n,d),ky=enc(y);if(!Y.has(ky))continue;
    const v=mod(qx+(d===1?phase(x,i):-phase(y,i)),H);
    if(!pot.has(ky)){pot.set(ky,v);queue.push(ky)}else eq(pot.get(ky),v,"adjoint annulus flat");
   }
  }
 }
 const W=(x,i)=>mod((pot.get(enc(x))||0)+phase(x,i)-(pot.get(enc(step(x,i,n)))||0),Q);
 for(const k of Y){let x=dec(k);for(let i=0;i<2;i++)if(Y.has(enc(step(x,i,n)))){eq(mod(W(x,i),H),0,"local adjoint trivial");localEdges++}}
 let hol=0;
 for(let i=0;i<R;i++)hol+=W([i,0],0)+W([R,i],1)-W([i,R],0)-W([0,i],1);
 eq(mod(hol,Q),H,"opposite fundamental loop");annulus++;
}
console.log("PASS projected chain map, fill/cover, annular exact phases, local edges, inspected faces, global xy faces:",projection,fill,annulus,localEdges,localFaces,globalFaces);
