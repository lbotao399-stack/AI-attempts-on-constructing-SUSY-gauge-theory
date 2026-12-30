
function assert(ok,msg){if(!ok)throw Error(msg);}
function countAdjSwaps(a,b){let s=0;for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)if(Math.abs(a[i])>Math.abs(a[j]))s++;for(let i=0;i<b.length;i++)for(let j=i+1;j<b.length;j++)if(Math.abs(b[i])>Math.abs(b[j]))s++;return s;}
function reduced(word){
 const r=[0,0,0,0];for(const d of word)r[Math.abs(d)-1]+=Math.sign(d); return r;
}
function canonical(r){return r.flatMap((v,i)=>Array(Math.abs(v)).fill(Math.sign(v)*(i+1)));}
function same(a,b){return a.length===b.length&&a.every((v,i)=>v===b[i]);}
function norm(r){return r.reduce((s,v)=>s+Math.abs(v),0);}
const dirs=[1,-1,2,-2,3,-3,4,-4];
const paths=[[],...dirs.map(d=>[d]),...dirs.flatMap(d=>dirs.filter(e=>d!==-e).map(e=>[d,e]))];
let cnt=0;
for(const a of paths)for(const b of paths){
 if(norm(reduced(a))!==a.length||norm(reduced(b))!==b.length) continue;
 const r=reduced(a),t=reduced(b), cat=[...a,...b];
 const can=canonical(r.map((v,i)=>v+t[i]));
 assert(same(reduced(cat),reduced(can)),"path endpoints");
 if(a.length&&b.length)assert((a.length+b.length)**2<=4*a.length**2*b.length**2,"product defect");
 assert(countAdjSwaps(cat,can)<=(a.length+b.length)**2,"sorting count");
 cnt++;
}
assert(cnt===4225,"path fixtures");
assert(4*2*3**3===216,"cell support count");
assert(196n*32768n*2500n-5n*352836n*2500n-352836n*32768n>0n,"stronger uniform gap");


function normAtoms(atoms) {
 const R=[0,0,0,0],C=[0,0,0,0],H=[0,0,0,0];
 for(const [x,y,S,w] of atoms){R[x]+=w;C[y]+=w;for(const z of S)H[z]+=w;}
 return [Math.max(...R),Math.max(...C),Math.max(...H)];
}
const A=[[0,1,[0,1],3],[1,2,[0,1,2],5],[1,0,[0,1],7],[3,1,[1,2,3],1]];
const B=[[0,2,[0,1,2],4],[1,2,[1,2],2],[1,3,[1,2,3],8],[2,2,[2],6]];
const AB=[];
for(const [x,y,S,w] of A)for(const [z,t,T,v] of B)if(y===z)
 AB.push([x,t,[...new Set([...S,...T])],w*v]);
const [ra,ca,ha]=normAtoms(A),[rb,cb,hb]=normAtoms(B),[rab,cab,hab]=normAtoms(AB);
assert(rab<=ra*rb&&cab<=ca*cb&&hab<=ha*rb+ca*hb,"root-hit product");
