import assert from 'node:assert/strict';
const I=[1n,0n,0n,1n], D=[-1n,0n,0n,1n];
const mul=(a,b)=>[a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]];
const tr=a=>a[0]+a[3], prod=xs=>xs.reduce(mul,I);
let checks=0;
for(let N=3;N<=10;N++){
 for(let trial=0;trial<3;trial++){
  // u^a v^(ab) up to a common scalar. Negative bonds and rank-one zero bonds included.
  const T=Array.from({length:N},(_,t)=>{
    const u=BigInt(1+(t*3+trial)%5), v=BigInt(1+(t*5+trial)%7);
    const u2=u*u,v2=v*v;
    return (t+trial)%2?[1n,v2,u2*v2,u2]:[v2,1n,u2,u2*v2];
  });
  const A=Array.from({length:N+1},()=>Array(N+1));
  for(let a=0;a<=N;a++){A[a][a]=I;for(let b=a+1;b<=N;b++)A[a][b]=mul(A[a][b-1],T[b-1]);}
  const weights=Array.from({length:1<<N},(_,x)=>T.reduce((w,m,t)=>w*m[2*((x>>t)&1)+((x>>((t+1)%N))&1)],1n));
  const Z=weights.reduce((a,b)=>a+b,0n);
  assert.equal(Z,tr(A[0][N])); checks++;
  for(let q=0;q<1<<N;q++){
   let j=0,M=I;
   for(let t=0;t<N;t++)if((q>>t)&1){M=mul(mul(M,A[j][t]),D);j=t;}
   M=mul(M,A[j][N]);
   let brute=0n;
   for(let x=0;x<1<<N;x++){let s=1n;for(let t=0;t<N;t++)if(((q>>t)&1)&&!((x>>t)&1))s=-s;brute+=s*weights[x];}
   assert.equal(tr(M),brute); checks++;
  }
  let a0=0,a=0;
  for(a0=0;a0<2;a0++)for(let t=0;t<N-1;t++)for(a=0;a<2;a++)for(let b=0;b<2;b++){
   const suffix=A[t+1][N], suffixOrig=A[t][N];
   assert.equal(T[t][2*a]*suffix[a0]+T[t][2*a+1]*suffix[2+a0],suffixOrig[2*a+a0]); checks++;
   const plus=weights.reduce((u,w,x)=>(((x&1)===a0&&((x>>t)&1)===a&&((x>>(t+1))&1)===b)?u+w:u),0n);
   const prefix=A[0][t][2*a0+a];
   assert.equal(plus,prefix*T[t][2*a+b]*suffix[2*b+a0]); checks++;
  }
  assert.equal(tr(prod(T.slice(1).concat([T[0]]))),Z);checks++;
 }
}

for(let N=3;N<=6;N++){
 for(let trial=0;trial<3;trial++){
  const spin=(a,i)=>(a>>i)&1, K=(t,i,a,b)=>{
   const q=BigInt(1+(2*t+3*i+trial)%4);
   return (a===b)===((t+i+trial)%2===0)?q:1n;
  };
  const W=(t,a)=>{
   let q=1n;
   if(spin(a,0)===spin(a,1))q*=BigInt(t+2);
   if(spin(a,0))q*=BigInt(trial+1);if(spin(a,1))q*=2n;
   return q;
  };
  const modWord=(t,a,marks)=>(marks[t]===undefined||spin(a,marks[t]))?1n:-1n;
  for(const marks of [{},{0:0},{0:0,[N-1]:1},{1:1,[N-1]:0}]){
   let trace=0n;
   for(let k=0;k<4;k++){
    let x=Array.from({length:4},(_,a)=>+(a===k)).map(BigInt);
    for(let t=N-1;t>=0;t--){
     for(let i=0;i<2;i++){const y=x;x=y.map((_,a)=>K(t,i,spin(a,i),0)*y[a&~(1<<i)]+K(t,i,spin(a,i),1)*y[a|(1<<i)]);}
     x=x.map((v,a)=>v*W(t,a)*modWord(t,a,marks));
    }
    trace+=x[k];
   }
   let brute=0n;
   for(let q=0;q<4**N;q++){
    let v=1n;
    for(let t=0;t<N;t++){
     const a=(q>>(2*t))&3,b=(q>>(2*((t+1)%N)))&3;
     v*=W(t,a)*modWord(t,a,marks)*K(t,0,spin(a,0),spin(b,0))*K(t,1,spin(a,1),spin(b,1));
    }
    brute+=v;
   }
   assert.equal(trace,brute);checks++;
  }
 }
}
console.log('exact cyclic center strip checks:',checks);
