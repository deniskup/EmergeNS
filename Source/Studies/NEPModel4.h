/*
  ==============================================================================

  NEPModel4.h
  Created: Oct. 2026
  Author:  thkosc kosc.thomas@gmail.com

  ==============================================================================
*/
#pragma once

#include "JuceHeader.h"
#include "Simulation/Simulation.h"
#include "Simulation/NEP.h"
#include "Simulation/SteadyStates.h"
#include "Simulation/PhasePlane.h"

//#include <format>


struct ThermoKinPair
{
  double deltaG = 0.;
  double barr = 1.5;
  double kd = 0.;
};

struct CycleFreeEnergies
{
  double e2 = 0.;
  double e4 = 0.;
  double e5 = 0.;
};

struct Model4SteadyState
{
  SteadyState steadyState;
  juce::Array<std::pair<int, float>> seIDsteadyState;
  double barr = 0.;
  double deltaG = 0.;
  double kd = 0.;
  int simID = 0;
};

struct SteadyStatesIndex
{
  int indexA = -1;
  int indexB = -1;
  int indexSaddle = -1;
};

struct SteadyStates2PatchIndex
{
  int indexAA = -1;
  int indexAB = -1;
  int indexBA = -1;
  int indexBB = -1;
  int indexSaddle = -1;
};

struct SteadyStatesIndex2PATCH
{
  int indexA = -1;
  int indexB = -1;
  juce::Array<int> indexSaddle;
};


class NEPModel4 : public NEP::AsyncNEPListener,
                    public Simulation::AsyncSimListener
{
public:
  juce_DeclareSingleton(NEPModel4, true);
  NEPModel4();
  ~NEPModel4();
    
  juce::Array<double> string2array(juce::String str);

  void setConfig(std::map<juce::String, juce::String>);

  void initdGBarrPairsFromCSV();
  
  void startStudy();

  void finishStudy();

  bool update_dGbarr();

  CycleFreeEnergies solveFreeEnergies(const double&);

  bool isSteadyStateAlreadyIn(Model4SteadyState& sst, juce::Array<Model4SteadyState>& others);

  void requestSteadyStateSimulation();

  void findSteadyStatesUsingSimulations();

  void requestSteadyStateCalculation();

  void proceedToNext_dGbarr();

  bool arrangeSteadyStates(SteadyStatesIndex&);

  bool arrangeSteadyStates2PATCH(SteadyStates2PatchIndex&);

  bool writeCustomIC(const bool&, const SteadyStatesIndex&, const SteadyStates2PatchIndex&);

  void launchOneGDA();

  void retrieveSteadyStatesFromCalculation();

  void retrieveSteadyStatesFromSimu(ConcentrationGrid&);

  void saveToMetadata(const bool&);

  void saveSteadyStatesToFile();

  void updateInternalParameters();

  void loadPrecalculatedSST(const juce::String&);

  void passSteadyStatesToSimulation();

    
private:
    
  void newMessage(const NEP::NEPEvent &e) override;

  void newMessage(const Simulation::SimulationEvent &e) override;

    
  Simulation * simul;

  enum StudyType
  {
    STEADYSTATES,
    STEADYSTATES_SIMU,
    NEP1PATCH,
    NEP2PATCH,
    NONE
  };

  StudyType studytype = NONE;
  
  bool initializationOK = true;

  juce::Array<double> deltaG;
  juce::Array<double> barr;
  juce::Array<double> kd;
  juce::Array<ThermoKinPair> dGbarrpairs;
  int nIterations = 10;
  int nPoints = 10;
  double dtau = 1.;
  double alpha = 1.;
  bool detectConvergence = false;
  int checkpoints = 1000;
  juce::String action_threshold = "1e-7";
  juce::String stepDescentThreshold = "1e-5";
  std::string outputdir = "./gda";
  juce::String msolvePath = "";
  bool adaptiveStepDescent = false;
  bool usePrecalculatedSST = false;
  juce::String precalculatedSSTfile = "";
  int initialConditionNEP = 0; // 0 : straightline | 3 : custom initial condition
  int windowsize = 50;
  int maxflips = 5;
  bool lightSaving = false;

  juce::Array<Model4SteadyState> tempSteadyStates;
  juce::Array<Model4SteadyState> steadyStates;
  juce::Array<juce::Array<float>> initialConditions_sst_simu;
  
  //juce::Array<SchloglSteadyState> stableSteadyStates;
  //juce::Array<SchloglSteadyState> saddleSteadyStates;

  // variables related to real time state of the study
  double current_dg;
  double current_barr;
  double current_kd;
  int simID = 0;
  bool fromA2B = true; // NEP from A-A to B-B or reverse
  bool nepHasError = false;


  std::string outputfile = "";
  std::string logfilename = "";
  std::string metadatafile = "";
  juce::String file_pairs_dGbarr = "";

  ofstream logerrorfile;
  ofstream ofs_metadata;


  Eigen::MatrixXd cycleMatrix;

  juce::CriticalSection lock;

  uint32_t startTime;
  uint32_t endTime;
  uint32_t simIDStartTime;
  uint32_t simIDEndTime;

  // for pre-calculated steady states
  //using State = std::array<double, 12>
  struct Bin 
  {
    juce::Array<SteadyState> stationary_states;
  };
  struct Parameters 
  {
    double deltaG;
    double barr;
    double kd;
    bool operator==(const Parameters& other) const {
        return deltaG == other.deltaG && barr == other.barr && kd == other.kd;
    }
  };
  struct ParametersHash 
  {
    std::size_t operator()(const Parameters& p) const {
        std::size_t h1 = std::hash<double>{}(p.deltaG);
        std::size_t h2 = std::hash<double>{}(p.barr);
        std::size_t h3 = std::hash<double>{}(p.kd);

        return h1 ^ (h2 << 1) ^ (h3 << 2);
    }
  };
  juce::Array<Bin> bins_dg_barr;
  std::unordered_map<Parameters, std::size_t, ParametersHash> bin_index_map;

};
