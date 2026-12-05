// Exact CAR squares, parity singular contrast and native first-coarse-time formula.
const p=1000003,m=x=>(x%p+p)%p;
function pow(x,e){let y=1;while(e){if(e%2)y=m(y*x);x=m(x*x);e=Math.floor(e/2)}return y}
const inv=x=>pow(x,p-2);
let ct=0;const eq=(x,y)=>{if(m(x)!==m(y))throw Error('mismatch');ct++};
const mul=(...xs)=>xs.reduce((a,b)=>m(a*b),1);
function cliff(a,b){let s=1;for(let x=0;x<8;x++)if(a&(1<<x))for(let y=0;y<x;y++)if(b&(1<<y))s=-s;return [a^b,s]}
for(let j=0;j<503;j++){
 const f=Array.from({length:8},(_,k)=>m((k+2)*(j+3)-k*k));
 const D=Array(256).fill(0);
 for(let a=0;a<8;a++)for(let b=0;b<8;b++){const [c,s]=cliff(1<<a,1<<b);D[c]=m(D[c]+mul(s,f[a],f[b]));}
 eq(D[0],f.reduce((s,v)=>m(s+v*v),0));
 for(let a=1;a<256;a++)eq(D[a],0);
}
for(let j=1;j<=121;j++)for(let k=1;k<=93;k++){
 const plus=[j+k,j,k,1].sort((a,b)=>b-a),minus=[j+2*k,j+k,k+1,1].sort((a,b)=>b-a);
 const ord=[0,1,2,3]; 
 // Exact sorted matching lower than all 24 permutations (small integer fixtures).
 function rec(a,left){if(!left.length){const u=plus.reduce((s,v,i)=>s+(v-minus[a[i]])**2,0),v=plus.reduce((s,v,i)=>s+(v-minus[i])**2,0);if(u<v)throw Error('rearrangement');ct++;return}for(let i=0;i<left.length;i++)rec([...a,left[i]],left.filter((_,r)=>r!==i));}
 rec([],ord);
 const q=mul(j+k+1,inv(j+k+2)),N=6+2*(k%31),n=N/2;
 // r=2 relative loss from symmetrized two-arc energy contrast.
 const Mn=pow(q,N),q2=pow(q,2),qN2=pow(q,N-2);
 eq((1+Mn)-(q2+qN2),mul(1-q2,1-qN2)); 
 if(m(1+Mn))eq(mul(q2+qN2,inv(1+Mn)),mul(pow(q,n),pow(q,n-2)+inv(pow(q,n-2)),inv(1+Mn)));
}
console.log('passed '+ct+' exact CAR, parity matching and first-coarse-clock assertions');

// passed 421346 exact CAR, parity matching and first-coarse-clock assertions
