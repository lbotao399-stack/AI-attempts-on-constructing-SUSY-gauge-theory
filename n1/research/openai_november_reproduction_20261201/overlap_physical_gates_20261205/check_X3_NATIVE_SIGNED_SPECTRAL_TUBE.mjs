// Exact finite replay of the algebra used in the spectral tube proof.
// Python/Node-free BigInt; this tests kernels/differences, not physical inputs.
let ncheck=0;const ck=x=>{if(!x)throw Error('check '+ncheck);ncheck++};
const M=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], A=([a,b],[c,d])=>[a+c,b+d], N=([a,b],n)=>[a*n,b*n];
const S=(a,b)=>a.map((x,i)=>x-b[i]), E=(a,b)=>a.every((v,i)=>v===b[i]);
for(const [x,y,d] of [[3n,4n,5n],[-3n,4n,5n],[5n,12n,13n],[-5n,-12n,13n],[0n,1n,1n]]){
 let q=[1n,0n], U=1n,Um=0n;
 for(let n=1;n<=75;n++){q=M(q,[x,y]);ck(q[1]===y*U);[Um,U]=[U,2n*x*U-d*d*Um];}
}
const pow=(z,n)=>{let a=[1n,0n];for(let k=0;k<n;k++)a=M(a,z);return a;};
for(const [u,v,d] of [[3n,4n,5n],[-3n,4n,5n],[5n,12n,13n],[-5n,-12n,13n],[0n,1n,1n]])for(let m=1;m<=12;m++)for(let seed=1;seed<29;seed++){
 const L=4+seed%6, seq=Array.from({length:2*L+1},(_,i)=>BigInt(i-L)*BigInt((i+seed)%13));
 const e=(a,h)=>h>=0&&h<a.length?a[h]:0n;
 let b=seq;
 for(let j=0;j<m;j++)b=Array.from({length:b.length+1},(_,i)=>e(b,i)-e(b,i-1));
 const z=[u,v], D=b.length-1;
 const evalAt=a=>a.reduce((s,c,i)=>A(s,N(pow(z,i),c*d**BigInt(D-i))),[0n,0n]);
 const num=seq.reduce((s,c,i)=>A(s,N(pow(z,i),c*d**BigInt(seq.length-1-i))),[0n,0n]);
 ck(E(evalAt(b),M(pow([d-u,-v],m),num)));
}
for(let a=1;a<=50;a++)for(let L=2;L<=15;L++)for(let j=0;j<8;j++){
  const r1=1n<<BigInt(j),r2=1n<<BigInt((a+j)%8), R=BigInt(L);
  ck(BigInt(a)*R**4n <= BigInt(a)*R**4n*r1*r1*r2*r2); // ball radii exceed L^-1
}
console.log(ncheck+' exact spectral kernel recurrence, summation by parts, and unequal-ball checks');
