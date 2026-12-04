const kmax=8;
const pw=(x,k)=>x**BigInt(k);
const choose=(n,k)=>{let v=1n;for(let j=1;j<=k;j++)v=v*BigInt(n-j+1)/BigInt(j);return v};
const mat=(f)=>{let v1=BigInt(f%9-4),v2=BigInt((f*19)%13-6);return [v1*v1,v1*v2,v2*v2]};
const psd=([a,b,c])=>a>=0n&&c>=0n&&a*c>=b*b;
let checked=0;
for(let f=1;f<=512;f++)for(let k=1;k<=kmax;k++){
 let bin=[0n,0n,0n],direct=[0n,0n,0n],tail=[0n,0n,0n], s=(f*7)%18+1;
 for(let i=0;i<7;i++){
  const m=mat(11*f+17*i), q=(9*f+7*i)%20;
  let b=0n;for(let j=0;j<=k;j++)b+=(j%2?-1n:1n)*choose(k,j)*pw(BigInt(q),j)*pw(19n,k-j);
  const w=pw(BigInt(19-q),k), tw=q<s?pw(BigInt(19-s),k):0n;
  for(let z=0;z<3;z++){bin[z]+=b*m[z];direct[z]+=w*m[z];tail[z]+=tw*m[z]}
 }
 if(bin.some((z,i)=>z!==direct[i])||!psd(direct)||!psd(direct.map((z,i)=>z-tail[i])))throw Error("native tail moment");
 checked+=3;
}
if(4n*(pw(2n,48)+15n)<=pw(2n,48)*4n)throw Error("k=1 strict");
{const den=16n*pw(2n,16),num=pw(2n,16)+15n;if(4n*pw(10n*num,3)>=pw(den,3))throw Error("k=3 strict");}
console.log(checked+" exact longer-arc matrix checks and 2 strict mask comparisons");
