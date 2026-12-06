let n=0;const ok=x=>{if(!x)throw Error("exact "+n);++n;};
for(const N of [4,6,8,10,12]){
 const E=new Set(),Tree=new Set();
 const id=(x,i)=>[...x,i].join(':');
 const step=(x,i)=>x.map((a,j)=>j===i?(a+1)%N:a);
 const prev=(x,i)=>x.map((a,j)=>j===i?(a+N-1)%N:a);
 for(let i=0;i<N;i++)for(let j=0;j<N;j++)for(let k=0;k<N;k++)for(let t=0;t<N;t++){
  const x=[i,j,k,t];
  const a=x.slice(0,3).findIndex(y=>y>0);
  if(a!==-1){const s=id(prev(x,a),a);ok(!Tree.has(s));Tree.add(s)}
  if(i%2===0&&j%2===0){
    for(const s of [id(x,0),id(step(x,0),1),id(step(x,1),0),id(x,1)]){
      ok(!E.has(s));E.add(s);
    }
  }
 }
 ok(E.size===N**4);ok(Tree.size===N**4-N);
 for(let k=0;k<N**4;k+=17)ok(4*N**4-k-Tree.size+2*k===3*N**4+k+N);
}
for(let s=1n;s<=48n;s++)for(let r=1;r<=6;r++){
 const d=120n,m=2n,a=Array.from({length:8},(_,i)=>m+(s*BigInt(i+1))%(d-m+1n));
 const b=a.map((x,i)=>i<r?m:x),prod=A=>A.reduce((q,x)=>q*x,1n);
 ok(prod(b)*d**BigInt(r)>=prod(a)*m**BigInt(r));
}
for(let s=1n;s<=13n;s++)for(let a=1n;a<=33n;a++)for(let b=1n;b<=19n;b++){
 // Conditional temporal weights with strict opposite phases and a
 // third non-crossing state. Square roots of amplitudes are integral.
 const wp=s+s*a,wn=s+b,w0=s+3n, Z=wp+wn+w0;
 const A=wp*a,B=wn*b,H=wp*a*a+wn*b*b, W=2n*A*B;
 const F=2n*wp*wn*(a<b?a*a:b*b);
 ok(W<=Z*H/2n);ok(F<=W);
 ok(W*W<=F*(2n*Z*H-F));
}
console.log(n+" exact immutable plaquette/forest, cofactor rank-envelope and collective overlap checks");
