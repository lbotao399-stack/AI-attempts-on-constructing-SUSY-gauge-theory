// Extract outward decimal intervals from the independent center and forward-jet replays;
// propagate them using exact integers, no binary rounding.
const S=10n**60n,sgn=[-1,-1,1,1,-1,-1,1,-1];
function p(s){const neg=s[0]==="-";if(neg)s=s.slice(1);let [k,e="0"]=s.split("e"),[i,f=""]=k.split(".");return (neg?-1n:1n)*BigInt((i||"0")+f)*10n**BigInt(60+Number(e)-f.length);}
const v=(a,b)=>[p(a),p(b)];
const cent=[
 v("-1.891339e-18","-1.891292e-18"),v("-.464730e-18","-.464713e-18"),v("2.490625e-18","2.490691e-18"),v("1.015119e-18","1.015165e-18"),v("-1.176745e-18","-1.176724e-18"),v("-.494405e-18","-.494385e-18"),v("15.412e-33","15.417e-33"),v("-12.255e-33","-12.253e-33")];
const p2=[
 v("-1.887827e-18","-1.887826e-18"),v("-.463864e-18","-.463863e-18"),v("2.486063e-18","2.486065e-18"),v("1.013266e-18","1.013268e-18"),v("-1.174565e-18","-1.174564e-18"),v("-.493483e-18","-.493481e-18"),v("15.38604e-33","15.38606e-33"),v("-12.23126e-33","-12.23123e-33")];
const r2=[
 v("-3.513e-21","-3.465e-21"),v("-.867e-21","-.849e-21"),v("4.561e-21","4.628e-21"),v("1.851e-21","1.899e-21"),v("-2.181e-21","-2.159e-21"),v("-.924e-21","-.903e-21"),v("2.6749e-35","3.0083e-35"),v("-2.3203e-35","-2.1923e-35")];
const d1=["3.684e-15","3.449e-15","4.878e-15","4.695e-15","7.640e-16","7.553e-16","5.899e-28","1.537e-28"].map(p);
const d2=["3.681e-15","3.446e-15","4.873e-15","4.690e-15","7.632e-16","7.545e-16","5.893e-28","1.535e-28"].map(p);
const d3=["3.760e-18","3.524e-18","4.979e-18","4.798e-18","7.835e-19","7.726e-19","6.026e-31","1.569e-31"].map(p);
const box=(xs,ds)=>xs.map(([l,r],i)=>[l-ds[i]/100000n,r+ds[i]/100000n]);
const out1=box(cent,d1),out2=box(p2,d2),out3=box(r2,d3);
function sign(x){return x[0]>0n?1:x[1]<0n?-1:0;}
function a(x){return x<0n?-x:x;}
for(let i=0;i<8;i++){
 for(const L of [out1,out2,out3])if(sign(L[i])!==sgn[i])throw Error("loss of sign at "+i);
 const small=a(out1[i][i===0||i===1||i===4||i===5||i===7?1:0]);
 const big=a(out3[i][i===0||i===1||i===4||i===5||i===7?0:1]);
 if(big*250n>=small)throw Error("residual >= .4% at "+i);
}
console.log([out1,out2,out3].map(arr=>arr.map(x=>x.map(y=>Number(y)/1e60))));
